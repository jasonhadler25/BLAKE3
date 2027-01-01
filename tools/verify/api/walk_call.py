"""Machine-code verification of `Walk.Batches` against the release archive.

Covers both halves of `PlatformKernels` (`Walk/Contract.lean`):
1. Release-archive kernel proofs directly from `libblake3_servil_core.rlib`:
   - NEON hybrid chunk kernels `k1`, `k3..k10`, `kn4`, `kn5`, `kn6`, `kn8` (16 blocks,
     per-input counter; `k2` and `kn2` are proved by `chunk_call.py`).
   - NEON hybrid parent kernels `k1`, `p2..p5`, `p7..p9`, `pn2`, `pn4..pn6`, `pn10`
     (1 block, shared counter).
   - NEON hybrid partial-chunk kernels `q2..q9` at every `pblocks` in `1..=16`.
   - SME2 `sme2_packed64` at `tail_rem = 0` and `tail_rem` in `3..=15` for arbitrary
     `groups` in `[1, 2^40]`, plus `groups == 0` and `SVL != 16` zero-write rejection.
   - SME2 `sme2_hash16_parents_512`, `sme2_hash16_chunks_512`, and
     `sme2x2_hash_chunks_512` for arbitrary `groups` in `[1, 2^40]` (including inner
     block loops) and `SVL != 16` zero-write rejection.
2. Compiled AArch64 release shims for all four `PlatformKernels` methods:
   - `probe_walk_parents`: `compress_parents_parallel` across every `num_children` in
     `2..=32` (NEON) and `2..=256` (SME2), both `sha3` states, SME2 accept/decline.
   - `probe_walk_chunks`: `compress_chunks_parallel` across every length `1..=16384`
     (NEON) and `1..=131072` (SME2) via symbolic `last_len in [1, 63]` + concrete `64`
     and `partial == 0`, both `sha3` states, SME2 accept/decline.
   - `probe_walk_subtree`: `PlatformKernels::subtree` across NEON (always `None`),
     SME2 non-taken lengths (`None`), and SME2 `{256, 512, 1024}` KiB across both
     free (`WORKSPACE_BUSY == 0`, SME2 accept/decline) and contended (`WORKSPACE_BUSY == 1`).
   - `probe_walk_children`: `PlatformKernels::children` across NEON (always `None`),
     SME2 non-taken lengths (`None`), and SME2 `{32, 64, 128, 256, 512, 1024}` KiB
     across both free (SME2 accept/decline) and contended (`WORKSPACE_BUSY == 1`).
"""
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import aarch64 as arm
import induction
import lean_spec as spec
import prove_hybrid as hybrid
import shutil
import sme
import tweak_call
import workers
from aarch64 import Ptr, Region, Unproved
from z3 import (
    And, Array, BitVec, BitVecSort, BitVecVal, Concat, Extract, If, Lambda,
    Not, Or, Select, Solver, UDiv, UGE, UGT, ULE, ULT, ZeroExt, is_bv_value,
    is_const, simplify, substitute, unsat,
)

# Flags matching `src/lib.rs` and `C2SP.lean`.
CHUNK_START = 1
CHUNK_END = 2
PARENT = 4
ROOT = 8

WALK_PROBES = '''
#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_parents(
    children: *const u8,
    num_children: usize,
    key: &CVWords,
    flags: u8,
    platform: u8,
    out: *mut u8,
) -> usize {
    let p = if platform == 0 { Platform::NEON } else { Platform::SME2 };
    let c = unsafe { core::slice::from_raw_parts(children, num_children * OUT_LEN) };
    let o = unsafe { core::slice::from_raw_parts_mut(out, num_children.div_ceil(2) * OUT_LEN) };
    compress_parents_parallel(c, key, flags, p, o)
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_chunks(
    input: *const u8,
    len: usize,
    key: &CVWords,
    counter: u64,
    flags: u8,
    platform: u8,
    out: *mut u8,
) -> usize {
    let p = if platform == 0 { Platform::NEON } else { Platform::SME2 };
    let inp = unsafe { core::slice::from_raw_parts(input, len) };
    let max_chunks = len.div_ceil(CHUNK_LEN);
    let o = unsafe { core::slice::from_raw_parts_mut(out, max_chunks * OUT_LEN) };
    compress_chunks_parallel(inp, key, counter, flags, p, o)
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_subtree(
    input: *const u8,
    len: usize,
    ahead: usize,
    key: &CVWords,
    counter: u64,
    flags: u8,
    platform: u8,
    out: *mut u8,
) -> usize {
    let p = if platform == 0 { Platform::NEON } else { Platform::SME2 };
    if matches!(p, Platform::SME2) && crate::sme2::flat_subtree_takes(len) {
        let inp = unsafe { core::slice::from_raw_parts(input, len) };
        let o = unsafe { core::slice::from_raw_parts_mut(out, MAX_SIMD_DEGREE * OUT_LEN) };
        unsafe { crate::sme2::compress_subtree_flat(inp, ahead, key, counter, flags, o) }
    } else {
        0
    }
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_children(
    input: *const u8,
    len: usize,
    ahead: usize,
    key: &CVWords,
    counter: u64,
    flags: u8,
    platform: u8,
    out: &mut [u8; 2 * OUT_LEN],
) -> u8 {
    let p = if platform == 0 { Platform::NEON } else { Platform::SME2 };
    if matches!(p, Platform::SME2) && crate::sme2::flat_takes(len) {
        let inp = unsafe { core::slice::from_raw_parts(input, len) };
        *out = unsafe { crate::sme2::compress_subtree_flat_to_parent(inp, ahead, key, counter, flags) };
        1
    } else {
        0
    }
}
'''

NEON_WALK_CHUNK_KERNELS = (
    [(f'_blake3_servil_hybrid_k{n}', n) for n in (1, 3, 4, 5, 6, 7, 8, 9, 10)]
    + [(f'_blake3_servil_hybrid_kn{n}', n) for n in (4, 5, 6, 8)]
)
NEON_WALK_PARENT_KERNELS = (
    [('_blake3_servil_hybrid_k1', 1)]
    + [(f'_blake3_servil_hybrid_p{n}', n) for n in (2, 3, 4, 5, 7, 8, 9)]
    + [(f'_blake3_servil_hybrid_pn{n}', n) for n in (2, 4, 5, 6, 10)]
)
NEON_WALK_PARTIAL_KERNELS = [(f'_blake3_servil_hybrid_q{n}', n) for n in range(2, 10)]
SME2_WALK_ENTRIES = (
    '_blake3_servil_sme2_packed64',
    '_blake3_servil_sme2_hash16_chunks_512',
    '_blake3_servil_sme2_hash16_parents_512',
    '_blake3_servil_sme2x2_hash_chunks_512',
)

WALK_ARCHIVE_ENTRIES = sorted(
    {n for n, _ in NEON_WALK_CHUNK_KERNELS + NEON_WALK_PARENT_KERNELS + NEON_WALK_PARTIAL_KERNELS}
    | set(SME2_WALK_ENTRIES)
)


def _check_sme2_svl_reject(image, entry, stop, start_name=None):
    orig = sme.LANES
    try:
        for svl in (4, 8, 32, 64):
            sme.LANES = svl
            regions = {
                'a0': Region('a0', 64, False, None),
                'key': Region('key', 32, False, None),
                'out': Region('out', 512, True, None),
            }
            s = hybrid.Setup(image, entry, stop, regions, start_name=start_name)
            m = s.m
            m.x[0], m.x[1] = Ptr('a0', 0), Ptr('key', 0)
            m.x[2], m.x[3] = BitVec('arg2', 64), BitVec('arg3', 64)
            m.x[4], m.x[5] = Ptr('out', 0), BitVecVal(1, 64)
            arm.run(m, s.entry)
            if m.regions['out'].bytes:
                raise Unproved(f'{entry} svl={svl}: wrote out')
            if arm.concrete(m.x[0]) != svl:
                raise Unproved(f'{entry} svl={svl}: ret {m.x[0]}')
            if m.streaming or m.za is not None:
                raise Unproved(f'{entry} svl={svl}: left streaming/ZA active')
            hybrid.check_abi(m)
    finally:
        sme.LANES = orig


def _prove_sme2_packed64_tail(image, tail_rem):
    name, stop = '_blake3_servil_sme2_packed64', '_blake3_servil_sme2_packed64_end'
    if tail_rem == 0:
        tweak_call._prove_zero_and_svl_reject(image, name, stop, False, True)
    g, k = BitVec('len_groups', 64), BitVec('len_k', 64)
    inp_arr = Array('in_arr', BitVecSort(64), BitVecSort(8))
    key = hybrid.byte_symbols('key', 32)
    in_byte = lambda o: Select(inp_arr, arm.as_bv(o))
    total_lanes = g * 16 + tail_rem
    regions = {
        'input': Region('input', total_lanes * 64, False, in_byte),
        'key': Region('key', 32, False, lambda o: key[o]),
        'out': Region('out', total_lanes * 32, True, None),
    }
    regions['input'].symbolic_initial = True
    s = hybrid.Setup(image, name, stop, regions)
    m = s.m
    m.lengths = {'len_groups', 'len_k'}
    # Prove preheader `s.entry -> head` for ALL `g >= 1` (including `g == 1`!).
    m.assumptions = [UGE(g, 1), ULE(g, 1 << 40)]
    flags = BitVec('flags', 8)
    m.x[0], m.x[1] = Ptr('input', 0), Ptr('key', 0)
    m.x[2] = Concat(BitVec('hi_fl', 32), ZeroExt(24, flags) | BitVecVal(tail_rem << 12, 32))
    m.x[3], m.x[4] = Ptr('out', 0), g
    head = tweak_call._find_loop_head(image, name)
    kw = [simplify(w) for w in spec.words(key)]
    ctr0, bl, f32 = BitVecVal(0, 64), BitVecVal(64, 32), ZeroExt(24, flags)

    def check_lanes(mach, lane_ids):
        out = mach.regions['out']
        keys = set()
        for lid in lane_ids:
            padded = [in_byte(lid * 64 + j) for j in range(64)]
            want = spec.compress(kw, spec.words(padded), ctr0, bl, f32)[:8]
            offs = [arm.key(simplify(lid * 32 + j)) for j in range(32)]
            keys.update(offs)
            if any(o not in out.bytes for o in offs):
                raise Unproved(f'{name} tail={tail_rem}: lane {lid} missing')
            got = spec.words([out.bytes[o] for o in offs])
            for wi in range(8):
                if not hybrid.same(got[wi], want[wi]):
                    raise Unproved(f'{name} tail={tail_rem}: lane {lid} w{wi} differs')
        if set(out.bytes) != keys:
            raise Unproved(f'{name} tail={tail_rem}: extra output bytes')

    s0 = induction.run_to(m, s.entry, head)
    if s0.regions['out'].bytes:
        raise Unproved(f'{name} tail={tail_rem}: wrote before loop')
    s0_step = induction.snapshot(s0)
    s0_step.assumptions = [UGE(g, 2), ULE(g, 1 << 40)]
    s1 = induction.run_to(s0_step, head, head)
    check_lanes(s1, [BitVecVal(i, 64) for i in range(16)])
    gen = induction.Generalized(s0, s1, k)
    if s0.za is not None:
        idx = BitVec('in_idx', 64)
        shifted = Lambda([idx], Select(inp_arr, idx + 1024 * k))
        for tile, rows in enumerate(s0.za):
            for row, values in enumerate(rows):
                for lane, value in enumerate(values):
                    if inp_arr.decl().name() in arm.term_symbols(value):
                        gen.za[tile][row][lane] = simplify(substitute(value, (inp_arr, shifted)))
    if induction.mismatches(s0, gen, BitVecVal(0, 64)):
        raise Unproved(f'{name} tail={tail_rem}: base invariant mismatch')

    if tail_rem == 0:
        def check_step(endm, how):
            check_lanes(endm, [k * 16 + i for i in range(16)])
            if how == 'return':
                if not arm.holds(endm, g == k + 1):
                    raise Unproved(f'{name} tail=0: exited before k+1 == g')
                if arm.concrete(endm.x[0]) != 16 or endm.streaming or endm.za is not None:
                    raise Unproved(f'{name} tail=0: bad return/SME state')
                hybrid.check_abi(endm)
        kinds = induction.loop_step(gen, s0, k, [UGE(g, 1), ULE(g, 1 << 40), ULT(k, g)], head, check_step)
        if kinds['head'] < 1 or kinds['return'] < 1:
            raise Unproved(f'{name} tail=0: missing path ({kinds})')
    else:
        mk = gen.machine(s0, k)
        mk.assumptions = [UGE(g, 2), ULE(g, 1 << 40), ULT(k, g - 1)]
        ends = induction.paths(mk, head, {head})
        if len(ends) != 1 or ends[0][0].stopped_at != head or ends[0][1] != 'head':
            raise Unproved(f'{name} tail={tail_rem}: unexpected body exit')
        endm = ends[0][0]
        check_lanes(endm, [k * 16 + i for i in range(16)])
        bad = induction.mismatches(endm, gen, k + 1)
        if bad:
            raise Unproved(f'{name} tail={tail_rem}: step invariant mismatch {bad[:4]}')
        last_m = gen.machine(s0, g - 1)
        last_m.assumptions = [UGE(g, 1), ULE(g, 1 << 40)]
        ends1 = induction.paths(last_m, head, {head})
        if len(ends1) != 1 or ends1[0][0].stopped_at != head:
            raise Unproved(f'{name} tail={tail_rem}: final group did not reach tail')
        m_mid = ends1[0][0]
        check_lanes(m_mid, [(g - 1) * 16 + i for i in range(16)])
        m_mid.regions['out'].bytes.clear()
        ends2 = induction.paths(m_mid, head, {head})
        if len(ends2) != 1 or ends2[0][1] != 'return':
            raise Unproved(f'{name} tail={tail_rem}: overlapping tail did not return')
        m_end = ends2[0][0]
        if arm.concrete(m_end.x[0]) != 16 or m_end.streaming or m_end.za is not None:
            raise Unproved(f'{name} tail={tail_rem}: bad return/SME state')
        hybrid.check_abi(m_end)
        check_lanes(m_end, [g * 16 + i for i in range(tail_rem)])
    return f'{name}(tail={tail_rem}) every groups 1..=2^40'


def _prove_sme2_parents_archive(image, stop_pc):
    name, stop = '_blake3_servil_sme2_hash16_parents_512', '_blake3_servil_sme2_text_end'
    _check_sme2_svl_reject(image, name, stop, '_blake3_servil_sme2_hash16_chunks_512')
    g, k = BitVec('len_groups', 64), BitVec('len_k', 64)
    pairs = Array('pairs', BitVecSort(64), BitVecSort(8))
    key = hybrid.byte_symbols('key', 32)
    pair_byte = lambda o: Select(pairs, arm.as_bv(o))
    regions = {
        'pairs': Region('pairs', g * 1024, False, pair_byte),
        'key': Region('key', 32, False, lambda o: key[o]),
        'out': Region('out', g * 512, True, None),
    }
    regions['pairs'].symbolic_initial = True
    s = hybrid.Setup(image, name, stop, regions, start_name='_blake3_servil_sme2_hash16_chunks_512')
    m = s.m
    m.lengths = {'len_groups', 'len_k'}
    # Prove preheader `entry -> head` for ALL `g >= 1` (including `g == 1`!).
    m.assumptions = [UGE(g, 1), ULE(g, 1 << 40)]
    counter, flags = BitVec('counter', 64), BitVec('flags', 32)
    m.x[0], m.x[1], m.x[2], m.x[3], m.x[4], m.x[5] = (
        Ptr('pairs', 0), Ptr('key', 0), counter, Concat(BitVec('hi_fl', 32), flags), Ptr('out', 0), g,
    )
    entry = image.symbols[name]
    back = [
        int(ops[0].split()[0], 16) for pc, (mnem, ops) in sorted(image.code.items())
        if entry <= pc < stop_pc and mnem == 'b.ne' and entry <= int(ops[0].split()[0], 16) < pc
    ]
    head = back[-1]
    kw = [simplify(w) for w in spec.words(key)]

    def check_group(mach, kval):
        out = mach.regions['out']
        grp = arm.as_bv(kval)
        keys = set()
        for i in range(16):
            cv = spec.compress(
                kw,
                spec.words([pair_byte(1024 * grp + 64 * i + j) for j in range(64)]),
                counter, BitVecVal(64, 32), flags,
            )[:8]
            offs = [arm.key(grp * 512 + 32 * i + j) for j in range(32)]
            keys.update(offs)
            got = spec.words([out.bytes[o] for o in offs])
            for wi in range(8):
                if not hybrid.same(got[wi], cv[wi]):
                    raise Unproved(f'{name}: lane {i} w{wi} differs')
        if set(out.bytes) != keys:
            raise Unproved(f'{name}: extra output bytes')

    s0 = induction.run_to(m, entry, head)
    if s0.regions['out'].bytes:
        raise Unproved(f'{name}: wrote before loop')
    s0_step = induction.snapshot(s0)
    s0_step.assumptions = [UGE(g, 2), ULE(g, 1 << 40)]
    s1 = induction.run_to(s0_step, head, head)
    check_group(s1, 0)
    gen = induction.Generalized(s0, s1, k)
    idx = BitVec('pair_idx', 64)
    shifted = Lambda([idx], Select(pairs, idx + 1024 * k))
    for tile, rows in enumerate(s0.za):
        for row, values in enumerate(rows):
            for lane, value in enumerate(values):
                if pairs.decl().name() in arm.term_symbols(value):
                    gen.za[tile][row][lane] = simplify(substitute(value, (pairs, shifted)))
    if induction.mismatches(s0, gen, BitVecVal(0, 64)):
        raise Unproved(f'{name}: base invariant mismatch')

    def check_step(endm, how):
        check_group(endm, k)
        if how == 'return':
            if not arm.holds(endm, g == k + 1) or arm.concrete(endm.x[0]) != 16:
                raise Unproved(f'{name}: bad exit/return')
            if endm.streaming or endm.za is not None:
                raise Unproved(f'{name}: left SME active')
            hybrid.check_abi(endm)

    kinds = induction.loop_step(gen, s0, k, [UGE(g, 1), ULE(g, 1 << 40), ULT(k, g)], head, check_step)
    if kinds['head'] < 1 or kinds['return'] < 1:
        raise Unproved(f'{name}: missing path ({kinds})')
    return f'{name} every groups 1..=2^40'


def _import_sme2_modules_without_clang(usme=None, uhyb=None):
    """Import `prove_sme2` (and `prove_block_loop` / `prove_hybrid_loop`) without invoking
    system `clang`: all instructions and symbols come directly from the release archive `Image`."""
    orig_which = shutil.which
    if not any(orig_which(c) for c in ('clang-19', 'clang-18', 'clang-17', 'clang')):
        shutil.which = lambda cmd, *a, **kw: sys.executable if str(cmd).startswith('clang') else orig_which(cmd, *a, **kw)
    try:
        import prove_sme2
    finally:
        shutil.which = orig_which

    orig_asm = prove_sme2.assemble
    orig_asm_h = prove_sme2.assemble_hybrid
    orig_syms = arm.symbols
    orig_dis = arm.disassemble
    orig_te = prove_sme2.text_end
    try:
        if usme is not None:
            prove_sme2.assemble = lambda: usme
        if uhyb is not None:
            prove_sme2.assemble_hybrid = lambda: uhyb
        arm.symbols = lambda o: o.symbols if isinstance(o, hybrid.Image) else orig_syms(o)
        arm.disassemble = lambda o, a, b, **kw: ({pc: v for pc, v in o.code.items() if a <= pc < b}
                                                 if isinstance(o, hybrid.Image) else orig_dis(o, a, b, **kw))
        prove_sme2.text_end = lambda o: (max(o.code) + 4) if isinstance(o, hybrid.Image) else orig_te(o)
        pbl = phl = None
        if usme is not None:
            import prove_block_loop as pbl
        if uhyb is not None:
            import prove_hybrid_loop as phl
        return prove_sme2, pbl, phl
    finally:
        prove_sme2.assemble = orig_asm
        prove_sme2.assemble_hybrid = orig_asm_h
        arm.symbols = orig_syms
        arm.disassemble = orig_dis
        prove_sme2.text_end = orig_te


def _prove_sme2_chunks_archive(image):
    _check_sme2_svl_reject(
        image, '_blake3_servil_sme2_hash16_chunks_512', '_blake3_servil_sme2_text_end',
        '_blake3_servil_sme2_hash16_chunks_512',
    )
    usme = hybrid.Image({k.lstrip('_'): v for k, v in image.symbols.items()}, image.text, image.code, image.image)
    prove_sme2, pbl, _ = _import_sme2_modules_without_clang(usme=usme)
    start_m = usme.symbols['blake3_servil_sme2_hash16_messages_512']
    end_m = usme.symbols['blake3_servil_sme2_hash16_parents_512']
    head = exit_pc = None
    for addr, (mnem, ops) in sorted(usme.code.items()):
        if start_m <= addr < end_m and mnem == 'cbz' and ops[0] == 'x6':
            head, exit_pc = addr + 4, int(ops[1].split()[0], 16)
            break
    if head is None:
        raise Unproved('could not locate sme2_hash16_chunks_512 block loop')
    orig_init = prove_sme2.SmeSetup.__init__
    orig_h, orig_e = pbl.HEAD, pbl.EXIT
    try:
        pbl.HEAD, pbl.EXIT = head, exit_pc
        prove_sme2.SmeSetup.__init__ = lambda self, obj, entry, regions: hybrid.Setup.__init__(
            self, obj, entry, 'blake3_servil_sme2_text_end', regions,
            start_name='blake3_servil_sme2_hash16_chunks_512',
        )
        pbl.prove_step(usme, 1, chunks=True)
        pbl.prove_step(usme, 2, chunks=True)
        pbl.prove_every(usme, chunks=True)
    finally:
        prove_sme2.SmeSetup.__init__ = orig_init
        pbl.HEAD, pbl.EXIT = orig_h, orig_e
    return '_blake3_servil_sme2_hash16_chunks_512 block loop + every groups 1..=2^40'


def _prove_sme2_hybrid_archive(image, stop_name):
    _check_sme2_svl_reject(image, '_blake3_servil_sme2x2_hash_chunks_512', stop_name)
    uhyb = hybrid.Image({k.lstrip('_'): v for k, v in image.symbols.items()}, image.text, image.code, image.image)
    entry_h = uhyb.symbols['blake3_servil_sme2x2_hash_chunks_512']
    stop_u = stop_name.lstrip('_')
    head_h = uhyb.symbols.get('blake3_servil_sme2x2_hash_chunks_512_block')
    if head_h is None:
        blo = [
            (pc - int(ops[0].split()[0], 16), int(ops[0].split()[0], 16), pc + 4)
            for pc, (mnem, ops) in sorted(uhyb.code.items())
            if mnem in ('b.lo', 'b.cc') and entry_h <= int(ops[0].split()[0], 16) < pc
        ]
        _, head, exit_pc = max(blo)
        # Ensure `blake3_servil_sme2x2_hash_chunks_512_block` is present for `prove_hybrid_loop.loop_bounds`.
        uhyb = hybrid.Image({**uhyb.symbols, 'blake3_servil_sme2x2_hash_chunks_512_block': head},
                            uhyb.text, uhyb.code, uhyb.image)
    else:
        head = exit_pc = None
        for addr, (mnem, ops) in sorted(uhyb.code.items()):
            if addr >= head_h and mnem in ('b.lo', 'b.cc') and int(ops[0].split()[0], 16) == head_h:
                head, exit_pc = head_h, addr + 4
                break
    prove_sme2, _, phl = _import_sme2_modules_without_clang(uhyb=uhyb)
    orig_init = prove_sme2.HybridSetup.__init__
    orig_h, orig_e = phl.HEAD, phl.EXIT
    try:
        phl.HEAD, phl.EXIT = head, exit_pc
        prove_sme2.HybridSetup.__init__ = lambda self, obj, regions: hybrid.Setup.__init__(
            self, obj, 'blake3_servil_sme2x2_hash_chunks_512', stop_u, regions,
        )
        gen_a, s1_a, _ = phl.half_a(uhyb)
        gen_b, _, _ = phl.half_b(uhyb, gen_a, s1_a)
        phl.prove_one_group(uhyb, gen_a, gen_b)
        phl.prove_every(uhyb, gen_a, gen_b)
    finally:
        prove_sme2.HybridSetup.__init__ = orig_init
        phl.HEAD, phl.EXIT = orig_h, orig_e
    return '_blake3_servil_sme2x2_hash_chunks_512 block loop + every groups 1..=2^40'


def walk_kernel_cases(kernel):
    """Build all 171 release-archive kernel cases for `Walk.Batches`."""
    cases = []
    for name, n in NEON_WALK_CHUNK_KERNELS:
        cases.append(('walk_table', kernel.kernel(name, name + '_end'), name, n, 16, True))
    for name, n in NEON_WALK_PARENT_KERNELS:
        cases.append(('walk_table', kernel.kernel(name, name + '_end'), name, n, 1, False))
    for name, n in NEON_WALK_PARTIAL_KERNELS:
        img = kernel.kernel(name, name + '_end')
        uimg = hybrid.Image({k.lstrip('_'): v for k, v in img.symbols.items()}, img.text, img.code, img.image)
        for pb in range(1, 17):
            cases.append(('walk_partial', uimg, n, pb))
    p64_img = kernel.kernel('_blake3_servil_sme2_packed64', '_blake3_servil_sme2_packed64_end')
    for tr in (0, *range(3, 16)):
        cases.append(('walk_sme2_p64', p64_img, tr))
    sme_img = kernel.kernel('_blake3_servil_sme2_hash16_chunks_512', '_blake3_servil_sme2_text_end')
    sme_img = hybrid.Image(
        {
            **sme_img.symbols,
            '_blake3_servil_sme2_hash16_parents_512': kernel.symbols['_blake3_servil_sme2_hash16_parents_512'],
            '_blake3_servil_sme2_hash16_messages_512': kernel.symbols['_blake3_servil_sme2_hash16_messages_512'],
        },
        sme_img.text, sme_img.code, sme_img.image,
    )
    cases.append(('walk_sme2_parents', sme_img, kernel.symbols['_blake3_servil_sme2_xof16_512']))
    cases.append(('walk_sme2_chunks', sme_img, arm.LLVM_OBJDUMP))
    next_hyb = min(
        (pc, nm) for nm, pc in kernel.symbols.items()
        if pc > kernel.symbols['_blake3_servil_sme2x2_hash_chunks_512']
    )[1]
    hyb_img = kernel.kernel('_blake3_servil_sme2x2_hash_chunks_512', next_hyb)
    if 'blake3_servil_sme2x2_hash_chunks_512_block' in kernel.symbols:
        hyb_img = hybrid.Image(
            {**hyb_img.symbols, 'blake3_servil_sme2x2_hash_chunks_512_block': kernel.symbols['blake3_servil_sme2x2_hash_chunks_512_block']},
            hyb_img.text, hyb_img.code, hyb_img.image,
        )
    cases.append(('walk_sme2_hybrid', hyb_img, next_hyb, arm.LLVM_OBJDUMP))
    return cases


def prove_walk_kernel(case):
    kind = case[0]
    if kind == 'walk_table':
        _, img, name, n, blocks, per_ctr = case
        return (name, n, blocks, per_ctr), hybrid.prove_table(img, name, n, blocks, per_ctr)
    if kind == 'walk_partial':
        _, uimg, n, pb = case
        return (f'_blake3_servil_hybrid_q{n}', pb), hybrid.prove_partial(uimg, n, pb)
    if kind == 'walk_sme2_p64':
        _, img, tr = case
        return ('_blake3_servil_sme2_packed64', tr), _prove_sme2_packed64_tail(img, tr)
    if kind == 'walk_sme2_parents':
        _, img, stop_pc = case
        return ('_blake3_servil_sme2_hash16_parents_512', 'every'), _prove_sme2_parents_archive(img, stop_pc)
    if kind == 'walk_sme2_chunks':
        _, img, llvm_objdump = case
        if llvm_objdump:
            arm.LLVM_OBJDUMP = llvm_objdump
        return ('_blake3_servil_sme2_hash16_chunks_512', 'every'), _prove_sme2_chunks_archive(img)
    if kind == 'walk_sme2_hybrid':
        _, img, stop_name, llvm_objdump = case
        if llvm_objdump:
            arm.LLVM_OBJDUMP = llvm_objdump
        return ('_blake3_servil_sme2x2_hash_chunks_512', 'every'), _prove_sme2_hybrid_archive(img, stop_name)
    raise AssertionError(f'unknown walk kernel case: {kind}')


# ---------------------------------------------------------------------------
# Compiled AArch64 release-shim verification for `PlatformKernels`
# (`chunks`, `parents`, `subtree`, `children`)
# ---------------------------------------------------------------------------

PROVED_WALK_KERNELS = (
    {f'_blake3_servil_hybrid_k{n}' for n in range(1, 11)}
    | {f'_blake3_servil_hybrid_kn{n}' for n in (2, 4, 5, 6, 8)}
    | {f'_blake3_servil_hybrid_p{n}' for n in (2, 3, 4, 5, 7, 8, 9)}
    | {f'_blake3_servil_hybrid_pn{n}' for n in (2, 4, 5, 6, 10)}
    | {f'_blake3_servil_hybrid_q{n}' for n in range(2, 10)}
    | {
        '_blake3_servil_hybrid_c1',
        '_blake3_servil_sme2_packed64',
        '_blake3_servil_sme2_hash16_chunks_512',
        '_blake3_servil_sme2_hash16_parents_512',
        '_blake3_servil_sme2x2_hash_chunks_512',
    }
)


def _load_func_addend(obj, sym):
    """Load one function's code and relocations, combining `ARM64_RELOC_ADDEND`."""
    syms = obj.text_symbols
    start = syms[sym]
    nexts = [pc for pc in syms.values() if pc > start]
    end = min(nexts) if nexts else len(obj.text)
    code = arm.disassemble(obj.path, start, end, llvm=True)
    assert set(code) == set(range(start, end, 4))
    grouped = {}
    for p, kind, dest in obj.reloc:
        if start <= p < end:
            grouped.setdefault(p, []).append((kind, dest))
    rels = {}
    for p, items in grouped.items():
        addend = 0
        main = []
        for kind, dest in items:
            if kind == 'ARM64_RELOC_ADDEND':
                addend = int(dest, 16)
            else:
                main.append((kind, dest))
        assert len(main) == 1, (p, items)
        kind, dest = main[0]
        if kind == 'ARM64_RELOC_BRANCH26':
            op = code[p][0]
            if op == 'bl':
                assert obj.text[p:p + 4] == bytes.fromhex('00000094'), (p, dest)
            elif op == 'b':
                assert obj.text[p:p + 4] == bytes.fromhex('00000014'), (p, dest)
        rels[p] = (kind, dest, addend)
    return start, code, rels


def load_walk_program(obj, entries):
    """Load all reachable text functions, raw bytes, relocs, and rodata for walk probes.
    Uses per-section `--macho -r` relocation parsing (fail-closed) matching `chunk_call.py`."""
    import re
    code, rels, loaded = {}, {}, {}
    queue = list(entries)
    while queue:
        sym = queue.pop(0)
        if sym in loaded:
            continue
        start, fn_code, fn_rels = _load_func_addend(obj, sym)
        loaded[sym] = start
        code.update(fn_code)
        rels.update(fn_rels)
        for _, (kind, dest, _) in fn_rels.items():
            if (kind == 'ARM64_RELOC_BRANCH26' and dest in obj.text_symbols
                    and dest not in PROVED_WALK_KERNELS and dest not in loaded):
                if any(k in dest for k in ('panicking', 'slice_index_fail', 'expect_failed', '_OUTLINED_FUNCTION_')):
                    continue
                queue.append(dest)
    rodata_raw, rodata_ptrs, rodata_syms, rodata_base, rodata_size, rodata_valid, rodata_poisoned = obj._load_rodata()
    # Parse `__DATA_CONST,__const` (or `__DATA,__const`) `--macho -r` entries per-section,
    # fail-closed, resolving ONLY 8-byte non-pcrel external `UNSIGND` pointers to proved kernels!
    ro_sec_map = {}
    priv = arm.subprocess.check_output(
        [str(obj.tools / 'llvm-objdump'), '--macho', '--private-headers', str(obj.path)], text=True,
    ).splitlines()
    cur = {}
    for line in priv + ['Section']:
        s = line.strip()
        if s == 'Section':
            seg, sect = cur.get('segname'), cur.get('sectname')
            if seg in ('__DATA', '__DATA_CONST') and sect == '__const':
                ro_sec_map[(seg, sect)] = (int(cur['addr'], 16), int(cur['size'], 16))
            cur = {}
        elif ' ' in s:
            k, v = s.split(None, 1)
            cur[k] = v.strip()
    assert ro_sec_map, 'missing __DATA_CONST,__const section'
    rel_dump = arm.subprocess.check_output([str(obj.tools / 'llvm-objdump'), '--macho', '-r', str(obj.path)], text=True)
    ext_fn_ptrs = {}
    func_names_set = set()
    cur_sec = None
    in_table = False
    for raw_line in rel_dump.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_hdr = re.match(r'^Relocation information \(([^,]+),([^)]+)\)\s+(\d+)\s+entries$', line)
        if m_hdr:
            cur_sec = ro_sec_map.get((m_hdr.group(1).strip(), m_hdr.group(2).strip()))
            in_table = False
            continue
        if cur_sec is None:
            continue
        if line.startswith('address '):
            in_table = True
            continue
        if not in_table:
            continue
        m_row = re.match(
            r'^([0-9a-fA-F]+)\s+(True|False)\s+(.+?)\s+(True|False)\s+(\S+)\s+(True|False)\s+(.+)$',
            line,
        )
        assert m_row is not None, f'unparsed Mach-O relocation row: {line!r}'
        off = int(m_row.group(1), 16)
        pcrel, length_s, extern, rtype, scattered, target = (
            m_row.group(2), m_row.group(3).strip(), m_row.group(4),
            m_row.group(5), m_row.group(6), m_row.group(7).strip(),
        )
        sec_addr, sec_size = cur_sec
        pos = (sec_addr - rodata_base) + off
        is_u64 = (pcrel == 'False' and extern == 'True' and scattered == 'False'
                  and rtype == 'UNSIGND' and re.search(r'\b3\b', length_s) is not None)
        if is_u64 and 0 <= off <= sec_size - 8 and target in PROVED_WALK_KERNELS:
            # Verify zero addend in the slot (either raw 0 if undefined external, or `TEXT_BASE + sym_addr` if resolved by `_load_rodata`).
            slot_val = int.from_bytes(rodata_raw[pos:pos + 8], 'little')
            want_val = (0x1_0000_0000 + obj.text_symbols[target]) if target in obj.text_symbols else 0
            assert slot_val == want_val, (pos, target, hex(slot_val), hex(want_val))
            assert pos not in ext_fn_ptrs, (pos, target)
            ext_fn_ptrs[pos] = target
            func_names_set.add(target)
    # Keep every other unknown relocation poisoned; un-poison ONLY verified proved-kernel slots.
    ext_bytes = {pos + j for pos in ext_fn_ptrs for j in range(8)}
    walk_poisoned = rodata_poisoned - ext_bytes
    func_names = sorted(func_names_set)
    func_idx = {nm: i for i, nm in enumerate(func_names)}
    return {
        'code': code,
        'rels': rels,
        'syms': loaded,
        'text': obj.text,
        'rodata_raw': rodata_raw,
        'rodata_ptrs': rodata_ptrs,
        'ext_fn_ptrs': ext_fn_ptrs,
        'rodata_syms': rodata_syms,
        'rodata_base': rodata_base,
        'rodata_size': rodata_size,
        'rodata_valid': rodata_valid,
        'rodata_poisoned': walk_poisoned,
        'func_names': func_names,
        'func_idx': func_idx,
    }


def _as_int(v, m=None):
    if isinstance(v, int):
        return v
    c = arm.concrete(v)
    if c is not None:
        return c
    if m is not None and m.assumptions:
        bv = arm.as_bv(v)
        s = Solver()
        for a in m.assumptions:
            s.add(a)
        if str(s.check()) == 'sat':
            cand = s.model().eval(bv, model_completion=True)
            if is_bv_value(cand):
                val = cand.as_long()
                if arm.holds(m, bv == BitVecVal(val, bv.size())):
                    return val
    return None


def _bv_eq(a, b, m=None):
    a_bv = arm.as_bv(a)
    b_bv = arm.as_bv(b)
    if a_bv.eq(b_bv):
        return True
    if is_bv_value(a_bv) and is_bv_value(b_bv):
        return a_bv.as_long() == b_bv.as_long()
    if m is not None and m.assumptions:
        return arm.holds(m, a_bv == b_bv)
    return hybrid.same(a_bv, b_bv)


def _cv_key(bs):
    out = []
    for b in bs:
        if is_const(b) and not is_bv_value(b):
            out.append(b.decl().name())
        else:
            out.append(str(simplify(arm.as_bv(b))))
    return tuple(out)


def _fresh_cv(ctx, meaning):
    cid = ctx['next_cv']
    ctx['next_cv'] = cid + 1
    bs = tuple(BitVec(f'cv{cid}_{j}', 8) for j in range(32))
    ctx['cv_map'][_cv_key(bs)] = meaning
    return bs


def _read_bytes(m, ptr, n):
    assert isinstance(ptr, Ptr), f'expected Ptr, got {ptr!r}'
    if ptr.region == 'workspace' and hasattr(m, '_lease_held'):
        assert m._lease_held[0], f'workspace read without WORKSPACE_BUSY lease at {ptr!r}'
    off = ptr.offset if isinstance(ptr.offset, int) else arm.concrete(ptr.offset)
    if off is not None:
        reg = m.regions[ptr.region]
        sz = reg.size if isinstance(reg.size, int) else arm.concrete(reg.size)
        if sz is not None and 0 <= off and off + n <= sz:
            bmap, init = reg.bytes, reg.initial
            out = []
            for i in range(off, off + n):
                v = bmap.get(i)
                if v is None:
                    assert init is not None, f'read of unwritten {ptr.region}+{i}'
                    v = init(i)
                out.append(v)
            return tuple(out)
    return tuple(m.load(ptr + i, 1) for i in range(n))


def _write_bytes(m, ptr, bs):
    assert isinstance(ptr, Ptr), f'expected Ptr, got {ptr!r}'
    if ptr.region == 'workspace' and hasattr(m, '_lease_held'):
        assert m._lease_held[0], f'workspace write without WORKSPACE_BUSY lease at {ptr!r}'
    off = ptr.offset if isinstance(ptr.offset, int) else arm.concrete(ptr.offset)
    if off is not None:
        reg = m.regions[ptr.region]
        assert reg.writable, f'write to read-only {ptr.region}'
        sz = reg.size if isinstance(reg.size, int) else arm.concrete(reg.size)
        if sz is not None and 0 <= off and off + len(bs) <= sz:
            bmap = reg.bytes
            for i, b in enumerate(bs):
                bmap[off + i] = b
            return
    for i, b in enumerate(bs):
        m.store(ptr + i, b, 1)


def _check_key(m, key_ptr, expected_key, where):
    assert isinstance(key_ptr, Ptr), f'{where}: key not Ptr ({key_ptr!r})'
    got = _read_bytes(m, key_ptr, 32)
    for j in range(32):
        assert _bv_eq(got[j], expected_key[j]), f'{where}: key byte {j} mismatch'


def _read_ptr_table(m, tab_ptr, n):
    assert isinstance(tab_ptr, Ptr), f'table not Ptr: {tab_ptr!r}'
    out = []
    for i in range(n):
        p = m.load(tab_ptr + 8 * i, 8)
        assert isinstance(p, Ptr), f'table[{i}] not Ptr: {p!r}'
        out.append(p)
    return out


def _eval_cond(m, cond):
    assert m.nzcv is not None, f'missing nzcv for {cond}'
    return arm.CONDS[cond.lower()](*m.nzcv)


def _step_extra(m, pc, mnem, ops, text):
    """Handle the small set of AArch64 instructions emitted by LLVM in walk shims
    that are not in the core SIMD kernel decoder (`aarch64.py`). Returns True if handled."""
    if mnem == '<unknown>':
        word = struct.unpack_from('<I', text, pc)[0]
        # `casab Ws, Wt, [Xn]`: 0000 1000 111 Rs 0 11111 Rn Rt
        if (word & 0xffe0fc00) == 0x08e07c00:
            rs = (word >> 16) & 31
            rn = (word >> 5) & 31
            rt = word & 31
            addr = m.x[rn] if rn != 31 else m.x['sp']
            exp = Extract(7, 0, arm.as_bv(m.x[rs] if rs != 31 else BitVecVal(0, 64)))
            new = Extract(7, 0, arm.as_bv(m.x[rt] if rt != 31 else BitVecVal(0, 64)))
            old = m.load(addr, 1)
            old_c, exp_c = arm.concrete(old), arm.concrete(exp)
            assert old_c is not None and exp_c is not None, f'symbolic casab: old={old}, exp={exp}'
            if old_c == exp_c:
                m.store(addr, new, 1)
                if isinstance(addr, Ptr) and addr.region == 'busy' and hasattr(m, '_lease_held'):
                    if old_c == 0 and arm.concrete(new) == 1:
                        assert not m._lease_held[0], 'double acquire of WORKSPACE_BUSY lease'
                        m._lease_held[0] = True
            if rs != 31:
                m.x[rs] = ZeroExt(56, old)
            return True
        raise AssertionError(f'unknown opcode {word:#010x} at {pc:#x}')

    if mnem == 'stlrb':
        val = Extract(7, 0, arm.as_bv(m.reg(ops[0])))
        addr, wb, new = arm.mem_operand(m, ops, 1)
        if isinstance(addr, Ptr) and addr.region == 'busy' and hasattr(m, '_lease_held'):
            vc = arm.concrete(val)
            assert vc == 0 and m._lease_held[0], f'illegal WORKSPACE_BUSY release: val={vc}, held={m._lease_held[0]}'
            m._lease_held[0] = False
        m.store(addr, val, 1)
        if wb is not None:
            m.set(wb, new)
        return True

    if mnem == 'sxtb':
        w = 32 if ops[0].startswith('w') else 64
        v = Extract(7, 0, arm.as_bv(m.reg(ops[1])))
        sign = Extract(7, 7, v)
        ext = If(sign == BitVecVal(1, 1), BitVecVal((1 << (w - 8)) - 1, w - 8), BitVecVal(0, w - 8))
        res = simplify(Concat(ext, v))
        m.set(ops[0], res if w == 64 else ZeroExt(32, res))
        return True

    if mnem == 'umaddl':
        n = ZeroExt(32, Extract(31, 0, arm.as_bv(m.reg(ops[1]))))
        mm = ZeroExt(32, Extract(31, 0, arm.as_bv(m.reg(ops[2]))))
        a = m.reg(ops[3])
        prod = simplify(n * mm)
        m.set(ops[0], (a + prod) if isinstance(a, Ptr) else simplify(arm.as_bv(a) + prod))
        return True

    if mnem == 'udiv':
        w = 32 if ops[0].startswith('w') else 64
        a = arm.as_bv(m.reg(ops[1]))
        b = arm.as_bv(m.reg(ops[2]))
        if w == 32:
            a, b = Extract(31, 0, a), Extract(31, 0, b)
        bc = arm.concrete(b)
        ac = arm.concrete(a)
        assert bc is not None and bc != 0, f'non-concrete/zero udiv divisor {b}'
        q = BitVecVal(ac // bc, w) if ac is not None else simplify(UDiv(a, b))
        m.set(ops[0], q if w == 64 else ZeroExt(32, q))
        return True

    if mnem == 'rbit':
        w = 32 if ops[0].startswith('w') else 64
        v = arm.concrete(m.reg(ops[1]))
        assert v is not None, f'symbolic rbit at {pc:#x}'
        mask = (1 << w) - 1
        v &= mask
        out = 0
        for i in range(w):
            if (v >> i) & 1:
                out |= 1 << (w - 1 - i)
        m.set(ops[0], BitVecVal(out, 64))
        return True

    if mnem == 'clz':
        w = 32 if ops[0].startswith('w') else 64
        v = arm.concrete(m.reg(ops[1]))
        assert v is not None, f'symbolic clz at {pc:#x}'
        v &= (1 << w) - 1
        cnt = w if v == 0 else (w - v.bit_length())
        m.set(ops[0], BitVecVal(cnt, 64))
        return True

    if mnem in ('bfi', 'bfxil'):
        w = 32 if ops[0].startswith('w') else 64
        dst = arm.as_bv(m.reg(ops[0]))
        src = arm.as_bv(m.reg(ops[1]))
        lsb = arm.imm(ops[2])
        width = arm.imm(ops[3])
        if w == 32:
            dst, src = Extract(31, 0, dst), Extract(31, 0, src)
        if mnem == 'bfi':
            field = ZeroExt(w - width, Extract(width - 1, 0, src)) << lsb
            mask = BitVecVal(((1 << width) - 1) << lsb, w)
            res = simplify((dst & ~mask) | field)
        else:
            field = ZeroExt(w - width, Extract(lsb + width - 1, lsb, src))
            mask = BitVecVal((1 << width) - 1, w)
            res = simplify((dst & ~mask) | field)
        m.set(ops[0], res if w == 64 else ZeroExt(32, res))
        return True

    if mnem == 'ccmp':
        w = 32 if ops[0].startswith('w') else 64
        cond = ops[3]
        nzcv = arm.imm(ops[2])
        a = arm.as_bv(m.reg(ops[0]))
        b = BitVecVal(arm.imm(ops[1]), w) if ops[1].startswith('#') else arm.as_bv(m.reg(ops[1]))
        if w == 32:
            a, b = Extract(31, 0, a), Extract(31, 0, b)
        c_raw = _eval_cond(m, cond)
        c_expr = c_raw if isinstance(c_raw, bool) else simplify(c_raw)
        fn = bool((nzcv >> 3) & 1)
        fz = bool((nzcv >> 2) & 1)
        fc = bool((nzcv >> 1) & 1)
        fv = bool(nzcv & 1)
        if c_expr is True or str(c_expr) == 'True':
            r = simplify(a - b)
            ac, bc = arm.concrete(a), arm.concrete(b)
            if ac is not None and bc is not None:
                mask = (1 << w) - 1
                top = 1 << (w - 1)
                rv = (ac - bc) & mask
                m.nzcv = (bool(rv & top), rv == 0, ac >= bc, bool(((ac ^ bc) & (ac ^ rv)) & top))
            else:
                m.nzcv = (
                    simplify(Extract(w - 1, w - 1, r) == BitVecVal(1, 1)),
                    simplify(r == BitVecVal(0, w)),
                    simplify(UGE(a, b)),
                    simplify(Extract(w - 1, w - 1, (a ^ b) & (a ^ r)) == BitVecVal(1, 1)),
                )
        elif c_expr is False or str(c_expr) == 'False':
            m.nzcv = (fn, fz, fc, fv)
        else:
            r = simplify(a - b)
            nf = Extract(w - 1, w - 1, r) == BitVecVal(1, 1)
            zf = r == BitVecVal(0, w)
            cf = UGE(a, b)
            vf = Extract(w - 1, w - 1, (a ^ b) & (a ^ r)) == BitVecVal(1, 1)
            m.nzcv = (
                simplify(If(c_expr, nf, fn)),
                simplify(If(c_expr, zf, fz)),
                simplify(If(c_expr, cf, fc)),
                simplify(If(c_expr, vf, fv)),
            )
        return True

    # 2d NEON vector operations emitted by LLVM when vectorizing `SME2_WORKSPACE` pointer fill.
    if mnem == 'dup.2d':
        d = int(ops[0][1:])
        v = m.reg(ops[1])
        m.v[d] = [v, v]
        return True
    if mnem == 'movi.2d':
        d = int(ops[0][1:])
        val = BitVecVal(arm.imm(ops[1]), 64)
        m.v[d] = [val, val]
        return True
    if mnem == 'add.2d':
        d, a, b = int(ops[0][1:]), int(ops[1][1:]), int(ops[2][1:])
        va, vb = _v2d(m, a), _v2d(m, b)
        m.v[d] = [_add64(va[0], vb[0]), _add64(va[1], vb[1])]
        return True
    if mnem == 'shl.2d':
        d, a = int(ops[0][1:]), int(ops[1][1:])
        sh = arm.imm(ops[2])
        va = _v2d(m, a)
        m.v[d] = [simplify(arm.as_bv(va[0]) << sh), simplify(arm.as_bv(va[1]) << sh)]
        return True

    return False


def _v2d(m, idx):
    v = m.v[idx]
    if len(v) == 2:
        return v
    # Convert 4x32-bit lanes to 2x64-bit lanes (preserving any 64-bit values).
    assert len(v) == 4
    lo = simplify(Concat(arm.as_bv(v[1]), arm.as_bv(v[0])))
    hi = simplify(Concat(arm.as_bv(v[3]), arm.as_bv(v[2])))
    return [lo, hi]


def _add64(a, b):
    if isinstance(a, Ptr):
        return a + arm.as_bv(b)
    if isinstance(b, Ptr):
        return b + arm.as_bv(a)
    return simplify(arm.as_bv(a) + arm.as_bv(b))


def _step_q_mem(m, pc, mnem, ops):
    """Handle `ldr/str/ldp/stp q*` preserving 64-bit `Ptr` lanes in `m.v[idx]`."""
    if mnem in ('str', 'ldr') and ops[0].startswith('q'):
        d = int(ops[0][1:])
        addr, wb, new = arm.mem_operand(m, ops, 1)
        if mnem == 'str':
            v = _v2d(m, d)
            m.store(addr, v[0], 8)
            m.store(addr + 8, v[1], 8)
        else:
            m.v[d] = [m.load(addr, 8), m.load(addr + 8, 8)]
        if wb is not None:
            m.set(wb, new)
        return True
    if mnem in ('stp', 'ldp') and ops[0].startswith('q'):
        d1, d2 = int(ops[0][1:]), int(ops[1][1:])
        addr, wb, new = arm.mem_operand(m, ops, 2)
        if mnem == 'stp':
            v1, v2 = _v2d(m, d1), _v2d(m, d2)
            m.store(addr, v1[0], 8)
            m.store(addr + 8, v1[1], 8)
            m.store(addr + 16, v2[0], 8)
            m.store(addr + 24, v2[1], 8)
        else:
            m.v[d1] = [m.load(addr, 8), m.load(addr + 8, 8)]
            m.v[d2] = [m.load(addr + 16, 8), m.load(addr + 24, 8)]
        if wb is not None:
            m.set(wb, new)
        return True
    return False


def _clobber_caller_saved(m, ret0=None):
    for r in range(18):
        m.x[r] = BitVec(f'clob_x{r}', 64)
    for r in range(32):
        if not (8 <= r <= 15):
            m.v[r] = [BitVec(f'clob_v{r}_{j}', 32) for j in range(4)]
        else:
            # AAPCS64 preserves low 64 bits of v8..v15; high 64 bits are clobbered.
            v = m.v[r]
            if len(v) == 2:
                m.v[r] = [v[0], BitVec(f'clob_v{r}_hi', 64)]
            else:
                m.v[r] = [v[0], v[1], BitVec(f'clob_v{r}_2', 32), BitVec(f'clob_v{r}_3', 32)]
    m.nzcv = None
    if ret0 is not None:
        m.x[0] = ret0


def _meaning_of_chunk_ptr(ptr, ctr, ctx, where, m=None):
    """Verify a 1024-byte whole-chunk input pointer and counter match `input + 1024*i` at `counter + i`."""
    assert isinstance(ptr, Ptr) and ptr.region == 'input', f'{where}: bad chunk ptr {ptr!r}'
    off = _as_int(ptr.offset, m)
    assert off is not None and off % 1024 == 0, f'{where}: unaligned chunk offset {ptr.offset}'
    idx = off // 1024
    assert 0 <= idx < ctx['num_whole'], f'{where}: chunk idx {idx} out of range {ctx["num_whole"]}'
    want_ctr = simplify(ctx['counter'] + BitVecVal(idx, 64))
    assert _bv_eq(ctr, want_ctr), f'{where}: chunk {idx} counter mismatch ({ctr} vs {want_ctr})'
    return ('node', 0, idx)


def _meaning_of_parent_block(m, ptr, ctx, where):
    """Verify a 64-byte parent block holds adjacent sibling CVs and return parent meaning."""
    left = _read_bytes(m, ptr, 32)
    right = _read_bytes(m, ptr + 32, 32)
    lm = ctx['cv_map'].get(_cv_key(left))
    rm = ctx['cv_map'].get(_cv_key(right))
    assert lm is not None and rm is not None, f'{where}: parent input bytes not recognized CVs ({lm}, {rm})'
    if lm[0] == 'child' and rm[0] == 'child':
        li, ri = lm[1], rm[1]
        assert li % 2 == 0 and ri == li + 1, f'{where}: non-adjacent children {li}, {ri}'
        return ('parent', li // 2)
    if lm[0] == 'node' and rm[0] == 'node':
        ll, li = lm[1], lm[2]
        rl, ri = rm[1], rm[2]
        assert ll == rl and li % 2 == 0 and ri == li + 1, f'{where}: non-adjacent nodes {lm}, {rm}'
        return ('node', ll + 1, li // 2)
    raise AssertionError(f'{where}: unexpected parent child meanings {lm}, {rm}')


def _check_input_slice(m, ptr, expected_off, nbytes, where):
    """Verify `nbytes` bytes at `ptr` equal `input[expected_off .. expected_off + nbytes]`.
    Fast path: if `ptr` points directly into read-only `input` (never written) and
    `ptr.offset == expected_off` under `m.assumptions`, all `nbytes` match by identity."""
    in_reg = m.regions['input']
    if isinstance(ptr, Ptr) and ptr.region == 'input' and not in_reg.bytes:
        if _bv_eq(ptr.offset, expected_off, m):
            return
    raw = _read_bytes(m, ptr, nbytes)
    for j in range(nbytes):
        assert _bv_eq(raw[j], in_reg.initial(simplify(arm.as_bv(expected_off) + BitVecVal(j, 64))), m), (
            f'{where}: byte {j} mismatch'
        )


def _check_partial_block_bytes(m, ptr, part_off, blk_idx, blen, ctx, where):
    """Check one 64-byte zero-padded block of a partial chunk (`part_off .. total_len`)."""
    blk_off = simplify(arm.as_bv(part_off) + BitVecVal(64 * blk_idx, 64))
    rem = simplify(arm.as_bv(ctx['total_len']) - blk_off)
    if _as_int(rem, m) is not None and _as_int(blen, m) is not None:
        bl = _as_int(blen, m)
        assert 1 <= bl <= 64 and bl == min(64, _as_int(rem, m)), f'{where}: bad blen {bl} vs rem {rem}'
        _check_input_slice(m, ptr, blk_off, bl, f'{where}(blk {blk_idx})')
        if bl < 64:
            pad = _read_bytes(m, ptr + bl, 64 - bl)
            for j, b in enumerate(pad):
                assert arm.concrete(b) == 0, f'{where}: partial block {blk_idx} pad byte {bl + j} non-zero ({b})'
    else:
        raw = _read_bytes(m, ptr, 64)
        assert arm.holds(m, arm.as_bv(blen) == arm.as_bv(ctx['last_len'])), f'{where}: symbolic blen mismatch ({blen} vs {ctx["last_len"]})'
        prov = ctx['sym_copy'].get(_cv_key(raw))
        assert prov is not None, f'{where}: missing symbolic partial copy provenance at {ptr!r}'
        src_off, cpy_len, zeroed = prov
        assert _bv_eq(src_off, blk_off, m), f'{where}: partial copy src_off {src_off} != {blk_off}'
        assert arm.holds(m, arm.as_bv(cpy_len) == ZeroExt(56, arm.as_bv(ctx['last_len']))), f'{where}: partial copy len {cpy_len} != {ctx["last_len"]}'
        assert zeroed, f'{where}: partial buffer not zero-initialized before symbolic copy'


def _invoke_kernel(m, name, ctx):
    """Apply the proved C2SP contract of `name` to machine `m` and return True (or False to decline SME2)."""
    key = ctx['key']
    flags = ctx['flags']

    # --- libc helpers `_memcpy` and `_bzero` ---
    if name == '_memcpy':
        dst, src, n = m.x[0], m.x[1], m.x[2]
        assert isinstance(dst, Ptr) and isinstance(src, Ptr), f'_memcpy non-Ptr {dst!r}, {src!r}'
        nc = arm.concrete(n)
        if nc is not None:
            s_off = _as_int(src.offset, m)
            d_off = _as_int(dst.offset, m)
            s_ptr = Ptr(src.region, s_off) if s_off is not None else src
            d_ptr = Ptr(dst.region, d_off) if d_off is not None else dst
            for i in range(nc):
                m.store(d_ptr + i, m.load(s_ptr + i, 1), 1)
        else:
            # Symbolic length copy (used only for the final `1..=63` partial chunk bytes into a zeroed 64B block).
            assert src.region == 'input', f'symbolic _memcpy from non-input {src!r}'
            src_off = _as_int(src.offset, m)
            src_off_expr = BitVecVal(src_off, 64) if src_off is not None else arm.as_bv(src.offset)
            dst_off = _as_int(dst.offset, m)
            assert dst_off is not None, f'symbolic _memcpy dst offset: {dst!r}'
            # Check destination 64-byte slot was zeroed beforehand!
            zeroed = all(arm.concrete(m.load(dst + j, 1)) == 0 for j in range(64))
            sym_blk = tuple(BitVec(f'symcopy_{len(ctx["sym_copy"])}_{j}', 8) for j in range(64))
            ctx['sym_copy'][_cv_key(sym_blk)] = (src_off_expr, arm.as_bv(n), zeroed)
            for j in range(64):
                m.store(dst + j, sym_blk[j], 1)
        _clobber_caller_saved(m, ret0=dst)
        return True

    if name == '_bzero':
        dst, n = m.x[0], m.x[1]
        nc = arm.concrete(n)
        assert isinstance(dst, Ptr) and nc is not None, f'_bzero bad args {dst!r}, {n!r}'
        for i in range(nc):
            m.store(dst + i, BitVecVal(0, 8), 1)
        _clobber_caller_saved(m)
        return True

    # --- Multi-block scalar C1 kernel: `c1(input, blocks, cv_in, counter, packed, out, last)` ---
    if name == '_blake3_servil_hybrid_c1':
        inp_ptr, blks_v, cv_in_ptr, ctr, packed, out_ptr, last_ptr = (
            m.x[0], m.x[1], m.x[2], m.x[3], m.x[4], m.x[5], m.x[6],
        )
        blks = _as_int(blks_v, m)
        assert blks is not None and 1 <= blks <= 16, f'c1: bad blocks {blks_v}'
        fl = simplify(Extract(7, 0, arm.as_bv(packed)))
        sf = simplify(Extract(15, 8, arm.as_bv(packed)))
        ef = simplify(Extract(23, 16, arm.as_bv(packed)))
        last_len = simplify(Extract(31, 24, arm.as_bv(packed)))
        all_fl = simplify(fl | sf | ef)
        assert _bv_eq(all_fl & BitVecVal(ROOT, 8), BitVecVal(0, 8)), f'c1: ROOT set ({all_fl})'
        # Single-block parent compression (used by `walk_neon_contended` when merging two CVs).
        if blks == 1 and _bv_eq(all_fl, simplify(flags | BitVecVal(PARENT, 8))):
            _check_key(m, cv_in_ptr, key, 'c1(parent)')
            assert _as_int(ctr, m) == 0, f'c1(parent): counter {ctr} != 0'
            assert _as_int(last_len, m) == 64, f'c1(parent): last_len {last_len} != 64'
            meaning = _meaning_of_parent_block(m, last_ptr, ctx, 'c1(parent)')
            _write_bytes(m, out_ptr, _fresh_cv(ctx, meaning))
            _clobber_caller_saved(m)
            return True
        assert _bv_eq(all_fl & BitVecVal(PARENT, 8), BitVecVal(0, 8)), f'c1: PARENT set ({all_fl})'
        first_fl = simplify(fl | sf)
        last_fl = simplify(fl | ef)
        if blks == 1:
            first_fl = last_fl = all_fl
        else:
            assert _bv_eq(fl, flags), f'c1: multi-block base flags mismatch ({fl} vs {flags})'
        assert _bv_eq(first_fl & BitVecVal(0xf0, 8), flags), f'c1: domain flags mismatch ({first_fl} vs {flags})'
        assert _bv_eq(last_fl & BitVecVal(0xf0, 8), flags), f'c1: last domain flags mismatch ({last_fl} vs {flags})'
        has_start = _bv_eq(first_fl & BitVecVal(CHUNK_START, 8), BitVecVal(CHUNK_START, 8))
        has_end = _bv_eq(last_fl & BitVecVal(CHUNK_END, 8), BitVecVal(CHUNK_END, 8))
        if not has_start:
            assert _bv_eq(first_fl & BitVecVal(CHUNK_START, 8), BitVecVal(0, 8))
        if not has_end:
            assert _bv_eq(last_fl & BitVecVal(CHUNK_END, 8), BitVecVal(0, 8))
        sym_w = not isinstance(ctx['num_whole'], int)
        if has_start:
            _check_key(m, cv_in_ptr, key, 'c1(start)')
            if sym_w:
                assert _bv_eq(ctr, simplify(ctx['counter'] + ctx['num_whole']), m), f'c1(sym_w): bad counter {ctr}'
                idx = 'w_sym'
            else:
                idx = _as_int(simplify(arm.as_bv(ctr) - ctx['counter']), m)
                assert idx is not None and 0 <= idx <= ctx['num_whole'], f'c1: bad chunk idx {idx}'
            blk_idx = 0
        else:
            prev = ctx['cv_map'].get(_cv_key(_read_bytes(m, cv_in_ptr, 32)))
            assert prev is not None and prev[0] == 'c1_state', f'c1: unrecognized chaining cv {prev}'
            _, idx, blk_idx, prev_ctr = prev
            assert _bv_eq(ctr, prev_ctr, m), f'c1: counter changed mid-chunk'
        part_off = simplify(ctx['num_whole'] * BitVecVal(1024, 64)) if idx == 'w_sym' else BitVecVal(1024 * idx, 64)
        # Verify blocks `0 .. blks - 2` come from `inp_ptr` (each 64 full bytes)
        if blks > 1:
            _check_input_slice(m, inp_ptr, simplify(part_off + BitVecVal(64 * blk_idx, 64)), 64 * (blks - 1), f'c1(chunk {idx})')
        # Verify final block `blks - 1` comes from `last_ptr` with `last_len`!
        last_b = blk_idx + blks - 1
        if not sym_w and idx < ctx['num_whole']:
            assert _as_int(last_len, m) == 64, f'c1: whole chunk last_len {last_len} != 64'
            assert has_end == (last_b == 15), f'c1: whole chunk end mismatch (last_b={last_b}, end={has_end})'
            _check_input_slice(m, last_ptr, simplify(part_off + BitVecVal(64 * last_b, 64)), 64, f'c1(whole {idx} last {last_b})')
            meaning = ('node', 0, idx) if has_end else ('c1_state', idx, last_b + 1, ctr)
        else:
            assert ctx['has_partial'], 'c1: partial chunk when has_partial=False'
            if has_end:
                assert last_b == ctx['pblocks'] - 1, f'c1: partial end blk {last_b} != {ctx["pblocks"] - 1}'
                _check_partial_block_bytes(m, last_ptr, part_off, last_b, last_len, ctx, 'c1(partial_end)')
                meaning = ('partial', idx)
            else:
                assert last_b < ctx['pblocks'] - 1, f'c1: partial non-end blk {last_b}'
                assert _as_int(last_len, m) == 64, f'c1: partial non-end last_len {last_len} != 64'
                _check_input_slice(m, last_ptr, simplify(part_off + BitVecVal(64 * last_b, 64)), 64, f'c1(partial blk {last_b})')
                meaning = ('c1_state', idx, last_b + 1, ctr)
        out_cv = _fresh_cv(ctx, meaning)
        _write_bytes(m, out_ptr, out_cv)
        _clobber_caller_saved(m)
        return True

    # --- NEON hybrid table kernels: `k1..k10`, `kn2..kn8`, `p2..p9`, `pn2..pn10` ---
    if name.startswith('_blake3_servil_hybrid_'):
        short = name[len('_blake3_servil_hybrid_'):]
        if short.startswith('q'):
            n = int(short[1:])
            tab_ptr, blocks, key_ptr, ctr, packed, out_ptr, partial_arg = (
                m.x[0], m.x[1], m.x[2], m.x[3], m.x[4], m.x[5], m.x[6],
            )
            assert arm.concrete(blocks) == 16, f'{name}: blocks={blocks}'
            _check_key(m, key_ptr, key, name)
            fl = simplify(Extract(7, 0, arm.as_bv(packed)))
            sf = simplify(Extract(15, 8, arm.as_bv(packed)))
            ef = simplify(Extract(23, 16, arm.as_bv(packed)))
            assert _bv_eq(fl, flags) and arm.concrete(sf) == CHUNK_START and arm.concrete(ef) == CHUNK_END, (
                f'{name}: flags/start/end mismatch'
            )
            pblocks = _as_int(simplify(Extract(7, 0, arm.as_bv(partial_arg))), m)
            last_len = simplify(Extract(15, 8, arm.as_bv(partial_arg)))
            assert pblocks == ctx['pblocks'], f'{name}: pblocks {pblocks} != {ctx["pblocks"]}'
            ptrs = _read_ptr_table(m, tab_ptr, n + 1)
            for i in range(n):
                meaning = _meaning_of_chunk_ptr(ptrs[i], simplify(arm.as_bv(ctr) + BitVecVal(i, 64)), ctx, f'{name}[{i}]')
                _write_bytes(m, out_ptr + 32 * i, _fresh_cv(ctx, meaning))
            # Last entry `ptrs[n]` is the partial chunk buffer (zero-padded `64 * pblocks` bytes)!
            part_idx = ctx['num_whole']
            assert _bv_eq(simplify(arm.as_bv(ctr) + BitVecVal(n, 64)), simplify(ctx['counter'] + BitVecVal(part_idx, 64))), (
                f'{name}: partial counter mismatch'
            )
            if pblocks > 1:
                _check_input_slice(m, ptrs[n], 1024 * part_idx, 64 * (pblocks - 1), f'{name}(partial)')
            _check_partial_block_bytes(m, ptrs[n] + 64 * (pblocks - 1), 1024 * part_idx, pblocks - 1, last_len, ctx, name)
            _write_bytes(m, out_ptr + 32 * n, _fresh_cv(ctx, ('partial', part_idx)))
            _clobber_caller_saved(m)
            return True

        # Regular table kernels: `kN`/`knN` (chunks or 1-block parent for `k1`), `pN`/`pnN` (parents)
        is_parent_kern = short.startswith('p')
        n = int(''.join(c for c in short if c.isdigit()))
        tab_ptr, blocks_v, key_ptr, ctr, packed, out_ptr = m.x[0], m.x[1], m.x[2], m.x[3], m.x[4], m.x[5]
        blocks = arm.concrete(blocks_v)
        _check_key(m, key_ptr, key, name)
        fl = simplify(Extract(7, 0, arm.as_bv(packed)))
        sf = arm.concrete(simplify(Extract(15, 8, arm.as_bv(packed))))
        ef = arm.concrete(simplify(Extract(23, 16, arm.as_bv(packed))))
        ll = arm.concrete(simplify(Extract(31, 24, arm.as_bv(packed))))
        ptrs = _read_ptr_table(m, tab_ptr, n)
        if blocks == 16:
            assert not is_parent_kern, f'{name}: parent kernel called with 16 blocks'
            assert _bv_eq(fl, flags) and sf == CHUNK_START and ef == CHUNK_END and ll in (0, 64), (
                f'{name}: bad chunk packed flags'
            )
            for i in range(n):
                meaning = _meaning_of_chunk_ptr(ptrs[i], simplify(arm.as_bv(ctr) + BitVecVal(i, 64)), ctx, f'{name}[{i}]')
                _write_bytes(m, out_ptr + 32 * i, _fresh_cv(ctx, meaning))
        elif blocks == 1:
            assert is_parent_kern or short == 'k1', f'{name}: non-parent kernel called with blocks=1'
            assert arm.concrete(ctr) == 0, f'{name}: parent counter {ctr} != 0'
            assert _bv_eq(fl, simplify(flags | BitVecVal(PARENT, 8))) and sf == 0 and ef == 0 and ll in (0, 64), (
                f'{name}: bad parent packed flags'
            )
            for i in range(n):
                meaning = _meaning_of_parent_block(m, ptrs[i], ctx, f'{name}[{i}]')
                _write_bytes(m, out_ptr + 32 * i, _fresh_cv(ctx, meaning))
        else:
            raise AssertionError(f'{name}: unexpected blocks={blocks}')
        _clobber_caller_saved(m)
        return True

    # --- SME2 kernels (with explicit accept/decline SVL control!) ---
    if name.startswith('_blake3_servil_sme2'):
        if not ctx['sme2_accept']:
            # Return an arbitrary non-16 SVL (symbolic `svl_dec != 16` or concrete `8`/`32`).
            _clobber_caller_saved(m, ret0=BitVecVal(ctx.get('decline_svl', 8), 64))
            return False
        if name == '_blake3_servil_sme2_packed64':
            inp_ptr, key_ptr, flags_arg, out_ptr, groups_v = m.x[0], m.x[1], m.x[2], m.x[3], m.x[4]
            groups = arm.concrete(groups_v)
            assert groups is not None and 1 <= groups <= (1 << 40), f'{name}: bad groups {groups_v}'
            _check_key(m, key_ptr, key, name)
            fl = simplify(Extract(7, 0, arm.as_bv(flags_arg)))
            tail_rem = arm.concrete(simplify(Extract(15, 12, arm.as_bv(flags_arg))))
            assert _bv_eq(fl, simplify(flags | BitVecVal(PARENT, 8))), f'{name}: flags mismatch'
            assert tail_rem == 0 or (3 <= tail_rem <= 15), f'{name}: illegal tail_rem {tail_rem}'
            total_lanes = groups * 16 + tail_rem
            for i in range(total_lanes):
                meaning = _meaning_of_parent_block(m, inp_ptr + 64 * i, ctx, f'{name}[{i}]')
                _write_bytes(m, out_ptr + 32 * i, _fresh_cv(ctx, meaning))
            _clobber_caller_saved(m, ret0=BitVecVal(16, 64))
            return True

        if name == '_blake3_servil_sme2_hash16_parents_512':
            pairs_ptr, key_ptr, ctr, fl_arg, out_ptr, groups_v = (
                m.x[0], m.x[1], m.x[2], m.x[3], m.x[4], m.x[5],
            )
            groups = arm.concrete(groups_v)
            assert groups is not None and 1 <= groups <= (1 << 40), f'{name}: bad groups {groups_v}'
            _check_key(m, key_ptr, key, name)
            assert arm.concrete(ctr) == 0, f'{name}: counter != 0'
            assert _bv_eq(simplify(Extract(7, 0, arm.as_bv(fl_arg))), simplify(flags | BitVecVal(PARENT, 8)))
            assert arm.concrete(simplify(Extract(31, 8, arm.as_bv(fl_arg)))) == 0
            for i in range(16 * groups):
                left = _read_bytes(m, pairs_ptr + 64 * i, 32)
                right = _read_bytes(m, pairs_ptr + 64 * i + 32, 32)
                lm = ctx['cv_map'].get(_cv_key(left))
                rm = ctx['cv_map'].get(_cv_key(right))
                if (lm is not None and rm is not None and lm[0] == rm[0]
                        and ((lm[0] == 'child' and lm[1] % 2 == 0 and rm[1] == lm[1] + 1)
                             or (lm[0] == 'node' and lm[1] == rm[1] and lm[2] % 2 == 0 and rm[2] == lm[2] + 1))):
                    meaning = ('parent', lm[1] // 2) if lm[0] == 'child' else ('node', lm[1] + 1, lm[2] // 2)
                    _write_bytes(m, out_ptr + 32 * i, _fresh_cv(ctx, meaning))
                else:
                    # Slack lane (`i >= pairs` when `pairs < 16` in `flat_walk`): write untagged
                    # fresh bytes so any accidental read as a real node is immediately rejected!
                    sid = ctx['next_cv']
                    ctx['next_cv'] = sid + 1
                    _write_bytes(m, out_ptr + 32 * i, tuple(BitVec(f'slack{sid}_{j}', 8) for j in range(32)))
            _clobber_caller_saved(m, ret0=BitVecVal(16, 64))
            return True

        if name in ('_blake3_servil_sme2_hash16_chunks_512', '_blake3_servil_sme2x2_hash_chunks_512'):
            per_grp = 16 if 'hash16' in name else 18
            tab_ptr, key_ptr, ctr, fl_arg, out_ptr, groups_v = (
                m.x[0], m.x[1], m.x[2], m.x[3], m.x[4], m.x[5],
            )
            groups = arm.concrete(groups_v)
            assert groups is not None and 1 <= groups <= (1 << 40), f'{name}: bad groups {groups_v}'
            _check_key(m, key_ptr, key, name)
            fl = simplify(Extract(7, 0, arm.as_bv(fl_arg)))
            sf = arm.concrete(simplify(Extract(15, 8, arm.as_bv(fl_arg))))
            ef = arm.concrete(simplify(Extract(23, 16, arm.as_bv(fl_arg))))
            hi = arm.concrete(simplify(Extract(31, 24, arm.as_bv(fl_arg))))
            assert _bv_eq(fl, flags) and sf == CHUNK_START and ef == CHUNK_END and hi == 0, f'{name}: flags mismatch'
            n = per_grp * groups
            ptrs = _read_ptr_table(m, tab_ptr, n)
            for i in range(n):
                meaning = _meaning_of_chunk_ptr(ptrs[i], simplify(arm.as_bv(ctr) + BitVecVal(i, 64)), ctx, f'{name}[{i}]')
                _write_bytes(m, out_ptr + 32 * i, _fresh_cv(ctx, meaning))
            _clobber_caller_saved(m, ret0=BitVecVal(16, 64))
            return True

    raise AssertionError(f'unexpected external call in walk shim: {name}')


def _make_rodata_region(prog):
    raw = prog['rodata_raw']
    ptrs = prog['rodata_ptrs']
    ext_fn = prog['ext_fn_ptrs']
    fidx = prog['func_idx']
    valid = prog['rodata_valid']
    poisoned = prog['rodata_poisoned']

    def _ro_init(o, r=raw, v=valid, p=poisoned):
        if o not in v:
            raise Unproved(f'read from unmapped rodata gap at offset {o:#x}')
        if o in p:
            raise Unproved(f'read from unresolved/unsupported rodata relocation at offset {o:#x}')
        return BitVecVal(r[o], 8)

    reg = Region('rodata', len(raw), False, _ro_init)
    for off, val in ptrs.items():
        if off in valid and off not in poisoned:
            reg.bytes[off] = val
    for off, sym in ext_fn.items():
        p = Ptr('func', fidx[sym])
        for j in range(8):
            reg.bytes[off + j] = (p, j)
    return reg


def _resolve_data_reloc(dest, addend, prog):
    if 'DETECTED' in dest:
        return Ptr('detected', addend)
    if 'SME2_WORKSPACE' in dest:
        return Ptr('workspace', addend)
    if 'WORKSPACE_BUSY' in dest:
        return Ptr('busy', addend)
    if dest in prog['rodata_syms']:
        return Ptr('rodata', prog['rodata_syms'][dest] - prog['rodata_base'] + addend)
    raise AssertionError(f'unmapped data reloc: {dest} + {addend:#x}')


def _try_step_prfm_loop(m, code, pc, mnem, ops):
    """Verify and skip the bounded `prfm pldl2keep` loop in `flat_walk` for universal `ahead : u64`:
        pc+0:  cmp  r_end, r_line
        pc+4:  b.ls after
        pc+8:  prfm pldl2keep, [r_line]
        pc+12: add  r_line, r_line, #0x80
        pc+16: cmp  r_line, r_end
        pc+20: b.lo pc+8
        pc+24: (after)
    Checks that `r_line` and `r_end` point into the same region with `0 <= r_end - r_line <= 1 MiB`
    under `m.assumptions`, zero memory writes occur, and returns `pc + 24` with `r_line` havoced."""
    if mnem != 'cmp' or len(ops) != 2:
        return None
    i1 = code.get(pc + 4)
    i2 = code.get(pc + 8)
    i3 = code.get(pc + 12)
    i4 = code.get(pc + 16)
    i5 = code.get(pc + 20)
    if not (i1 and i2 and i3 and i4 and i5):
        return None
    r_end_s, r_line_s = ops[0], ops[1]
    back_ok = (
        (i4[0] == 'cmp' and i4[1] == [r_line_s, r_end_s] and i5[0] in ('b.lo', 'b.cc'))
        or (i4[0] == 'cmp' and i4[1] == [r_end_s, r_line_s] and i5[0] == 'b.hi')
    )
    if not (
        i1[0] == 'b.ls' and int(i1[1][0].split()[0], 16) == pc + 24
        and i2[0] == 'prfm' and i2[1][1].strip('[]') == r_line_s
        and i3[0] == 'add' and i3[1] == [r_line_s, r_line_s, '#0x80']
        and back_ok and int(i5[1][0].split()[0], 16) == pc + 8
    ):
        return None
    v_end, v_line = m.reg(r_end_s), m.reg(r_line_s)
    if isinstance(v_end, Ptr) and isinstance(v_line, Ptr):
        assert v_end.region == v_line.region, f'prfm loop region mismatch: {v_line} vs {v_end}'
        span = simplify(arm.as_bv(v_end.offset) - arm.as_bv(v_line.offset))
    else:
        span = simplify(arm.as_bv(v_end) - arm.as_bv(v_line))
    assert arm.holds(m, ULE(span, BitVecVal(1024 * 1024, 64))), f'prfm loop span unbounded: {span}'
    m.set(r_line_s, BitVec('prfm_line_end', 64))
    m.nzcv = None
    return pc + 24


def _run_walk(prog, entry_sym, regions, args, ctx, sha3, busy_init=0, stop_at_pc=None, resume=None):
    """Execute compiled AArch64 walk probe `entry_sym` from entry to return (or `stop_at_pc`).
    Checks AAPCS64 callee-saved registers, 16-byte SP, Darwin `x18`, `x30` return address,
    `WORKSPACE_BUSY` lease exclusivity/release, zero panic paths, and returns `(m, ret0)`."""
    code = prog['code']
    rels = prog['rels']
    syms = prog['syms']
    text = prog['text']
    fnames = prog['func_names']

    if resume is not None:
        m, pc, call_stack, saved_x, saved_v, saved_sp = resume
    else:
        regs = dict(regions)
        regs['rodata'] = _make_rodata_region(prog)
        regs['func'] = Region('func', max(1, len(fnames)) * 8, False, None)
        det_val = (1 | (4 if sha3 else 0) | (2 if ctx.get('platform', 0) == 1 else 0))
        regs['detected'] = Region('detected', 4, False, lambda o, d=det_val: BitVecVal((d >> (8 * o)) & 0xff, 8))
        regs['workspace'] = Region('workspace', 0x10000, True, lambda o: BitVecVal(0, 8))
        regs['busy'] = Region('busy', 8, True, lambda o, b=busy_init: BitVecVal(b if o == 0 else 0, 8))
        regs['stack'] = Region('stack', 0x20000, True, lambda o: BitVec(f'uninit_stk_{o}', 8))

        m = arm.Machine(code, regs)
        m._lease_held = [False]
        orig_access = m.access

        def _guarded_access(addr, n, write, _oa=orig_access, _lh=m._lease_held):
            if isinstance(addr, Ptr) and addr.region == 'workspace':
                assert _lh[0], f'workspace {"write" if write else "read"} without WORKSPACE_BUSY lease at {addr!r}'
            return _oa(addr, n, write)

        m.access = _guarded_access
        m.x['sp'] = Ptr('stack', 0x18000)
        m.x[30] = Ptr('ret', 0)
        for r in range(19, 30):
            m.x[r] = BitVec(f'callee_x{r}', 64)
        for r in range(8, 16):
            m.v[r] = [BitVec(f'callee_v{r}_{j}', 32) for j in range(4)]
        m.x[18] = BitVec('darwin_x18', 64)
        for i, a in enumerate(args):
            if i < 8:
                m.x[i] = a
            else:
                m.store(m.x['sp'] + 8 * (i - 8), a, 8)
        saved_x = {r: m.x[r] for r in range(19, 30)}
        saved_x[18] = m.x[18]
        saved_v = {r: (m.v[r][0], m.v[r][1]) for r in range(8, 16)}
        saved_sp = m.x['sp']
        pc = syms[entry_sym]
        call_stack = []

    steps = 0
    while steps < 2_000_000:
        if stop_at_pc is not None and pc == stop_at_pc:
            return m, (pc, list(call_stack), saved_x, saved_v, saved_sp)
        steps += 1
        mnem, ops = code[pc]
        for op in ops:
            tok = op.strip('[]!').split(',')[0].strip()
            assert tok not in ('x18', 'w18'), f'x18 touched at {pc:#x}: {mnem} {ops}'

        # Universal `ahead : u64` prefetch loop handler in `flat_walk`.
        prfm_after = _try_step_prfm_loop(m, code, pc, mnem, ops)
        if prfm_after is not None:
            pc = prfm_after
            continue

        rel = rels.get(pc)
        if rel is not None:
            kind, dest, addend = rel
            if kind == 'ARM64_RELOC_PAGE21':
                assert mnem == 'adrp'
                m.set(ops[0], _resolve_data_reloc(dest, addend, prog))
                pc += 4
                continue
            if kind == 'ARM64_RELOC_PAGEOFF12':
                target_ptr = _resolve_data_reloc(dest, addend, prog)
                if mnem == 'add':
                    base = m.reg(ops[1])
                    assert isinstance(base, Ptr) and base.region == target_ptr.region and _as_int(base.offset, m) == _as_int(target_ptr.offset, m), (
                        f'PAGEOFF12 add base mismatch at {pc:#x}: {base!r} vs {target_ptr!r}'
                    )
                    m.set(ops[0], target_ptr)
                    pc += 4
                    continue
                if mnem in ('ldr', 'ldrh', 'ldrb'):
                    base_reg = ops[1].strip('[]').split(',')[0].strip()
                    base = m.reg(base_reg)
                    assert isinstance(base, Ptr) and base.region == target_ptr.region and _as_int(base.offset, m) == _as_int(target_ptr.offset, m), (
                        f'PAGEOFF12 load base mismatch at {pc:#x}: {base!r} vs {target_ptr!r}'
                    )
                    if ops[0].startswith('q'):
                        m.v[int(ops[0][1:])] = [m.load(target_ptr, 8), m.load(target_ptr + 8, 8)]
                    else:
                        sz = 1 if mnem == 'ldrb' else 2 if mnem == 'ldrh' else (4 if ops[0].startswith('w') else 8)
                        val = m.load(target_ptr, sz)
                        m.set(ops[0], val if sz == 8 or isinstance(val, Ptr) else ZeroExt(64 - 8 * sz, arm.as_bv(val)))
                    pc += 4
                    continue
                if mnem in ('str', 'strh', 'strb'):
                    base_reg = ops[1].strip('[]').split(',')[0].strip()
                    base = m.reg(base_reg)
                    assert isinstance(base, Ptr) and base.region == target_ptr.region and _as_int(base.offset, m) == _as_int(target_ptr.offset, m), (
                        f'PAGEOFF12 store base mismatch at {pc:#x}: {base!r} vs {target_ptr!r}'
                    )
                    sz = 1 if mnem == 'strb' else 2 if mnem == 'strh' else (4 if ops[0].startswith('w') else 8)
                    val = m.reg(ops[0])
                    m.store(target_ptr, val if sz == 8 else Extract(8 * sz - 1, 0, arm.as_bv(val)), sz)
                    pc += 4
                    continue
                raise AssertionError(f'unhandled PAGEOFF12 {mnem} {ops} at {pc:#x}')
            if kind == 'ARM64_RELOC_BRANCH26':
                assert _as_int(m.x['sp'].offset) % 16 == 0, f'unaligned SP before {mnem} {dest} at {pc:#x}'
                if dest in syms:
                    if mnem == 'bl':
                        call_stack.append(pc + 4)
                        m.x[30] = Ptr('code', pc + 4)
                    pc = syms[dest]
                    continue
                if dest in PROVED_WALK_KERNELS or dest in ('_memcpy', '_bzero'):
                    _invoke_kernel(m, dest, ctx)
                    if mnem == 'bl':
                        pc += 4
                    else:
                        if not call_stack:
                            assert isinstance(m.x[30], Ptr) and m.x[30].region == 'ret' and m.x[30].offset == 0
                            break
                        want_ret = call_stack.pop()
                        assert isinstance(m.x[30], Ptr) and m.x[30].region == 'code' and m.x[30].offset == want_ret
                        pc = want_ret
                    continue
                raise AssertionError(f'unreachable/panic branch to {dest} at {pc:#x}')

        if mnem == 'blr':
            assert _as_int(m.x['sp'].offset) % 16 == 0, f'unaligned SP before blr at {pc:#x}'
            fn_ptr = m.reg(ops[0])
            assert isinstance(fn_ptr, Ptr) and fn_ptr.region == 'func', f'bad blr target {fn_ptr!r} at {pc:#x}'
            idx = _as_int(fn_ptr.offset)
            assert idx is not None and 0 <= idx < len(fnames), f'bad func idx {idx}'
            _invoke_kernel(m, fnames[idx], ctx)
            pc += 4
            continue

        if mnem == 'ret':
            if not call_stack:
                assert isinstance(m.x[30], Ptr) and m.x[30].region == 'ret' and m.x[30].offset == 0, (
                    f'bad top-level x30 at {pc:#x}: {m.x[30]!r}'
                )
                break
            want_ret = call_stack.pop()
            assert isinstance(m.x[30], Ptr) and m.x[30].region == 'code' and m.x[30].offset == want_ret, (
                f'corrupted x30 at {pc:#x}: {m.x[30]!r} != code+{want_ret:#x}'
            )
            pc = want_ret
            continue

        # Handle symbolic `csel` on `ahead` cleanly without failing on undecided condition.
        if mnem == 'csel' and m.nzcv is not None and any(not isinstance(f, bool) for f in m.nzcv):
            w = 32 if ops[0].startswith('w') else 64
            c_expr = _eval_cond(m, ops[3])
            va, vb = arm.as_bv(m.reg(ops[1])), arm.as_bv(m.reg(ops[2]))
            if w == 32:
                va, vb = Extract(31, 0, va), Extract(31, 0, vb)
            res = simplify(If(c_expr, va, vb))
            m.set(ops[0], res if w == 64 else ZeroExt(32, res))
            pc += 4
            continue

        if _step_q_mem(m, pc, mnem, ops) or _step_extra(m, pc, mnem, ops, text):
            pc += 4
            continue

        nxt = arm.step(m, pc, mnem, ops)
        if nxt == 'ret':
            if not call_stack:
                assert isinstance(m.x[30], Ptr) and m.x[30].region == 'ret' and m.x[30].offset == 0
                break
            want_ret = call_stack.pop()
            assert isinstance(m.x[30], Ptr) and m.x[30].region == 'code' and m.x[30].offset == want_ret
            pc = want_ret
            continue
        pc = (pc + 4) if nxt is None else nxt
    else:
        raise AssertionError(f'step budget exceeded in {entry_sym}')

    # Verify WORKSPACE_BUSY lease was released, AAPCS64 callee-saved registers, SP, and Darwin x18!
    assert not m._lease_held[0], f'{entry_sym}: returned while holding WORKSPACE_BUSY lease'
    assert (
        isinstance(m.x['sp'], Ptr)
        and m.x['sp'].region == saved_sp.region
        and _as_int(m.x['sp'].offset) == _as_int(saved_sp.offset)
    ), f'{entry_sym}: SP not restored ({m.x["sp"]} vs {saved_sp})'
    for r, want in saved_x.items():
        assert _bv_eq(m.x[r], want), f'{entry_sym}: callee-saved x{r} clobbered'
    for r, (w0, w1) in saved_v.items():
        v = m.v[r]
        if len(v) == 2:
            assert _bv_eq(Extract(31, 0, arm.as_bv(v[0])), w0) and _bv_eq(Extract(63, 32, arm.as_bv(v[0])), w1), (
                f'{entry_sym}: callee-saved d{r} clobbered'
            )
        else:
            assert _bv_eq(v[0], w0) and _bv_eq(v[1], w1), f'{entry_sym}: callee-saved d{r} clobbered'
    return m, m.x[0]


def _verify_parents_one(prog, num_children, platform, sha3, sme2_accept):
    key = tuple(BitVec(f'k_{i}', 8) for i in range(32))
    flags = Concat(BitVec('flags_hi', 4), BitVecVal(0, 4))
    cv_map = {}
    children_bytes = []
    for i in range(num_children):
        cv = tuple(BitVec(f'ch{i}_{j}', 8) for j in range(32))
        cv_map[_cv_key(cv)] = ('child', i)
        children_bytes.extend(cv)
    out_n = (num_children + 1) // 2
    regions = {
        'children': Region('children', 32 * num_children, False, lambda o, b=children_bytes: b[o]),
        'key': Region('key', 32, False, lambda o: key[o]),
        'out': Region('out', 32 * out_n, True, None),
    }
    ctx = {
        'key': key, 'flags': flags, 'counter': BitVecVal(0, 64),
        'num_whole': 0, 'has_partial': False, 'pblocks': 0, 'total_len': 0, 'last_len': None,
        'platform': platform, 'sme2_accept': sme2_accept,
        'cv_map': cv_map, 'next_cv': 0, 'sym_copy': {},
    }
    args = [
        Ptr('children', 0), BitVecVal(num_children, 64), Ptr('key', 0),
        Concat(BitVec('hi_flags', 32), ZeroExt(24, flags)),
        Concat(BitVec('hi_plat', 32), BitVecVal(platform, 32)),
        Ptr('out', 0),
    ]
    m, ret = _run_walk(prog, '_probe_walk_parents', regions, args, ctx, sha3)
    assert arm.concrete(ret) == out_n, f'parents({num_children}, p={platform}): ret {ret} != {out_n}'
    num_pairs = num_children // 2
    for i in range(num_pairs):
        got = _read_bytes(m, Ptr('out', 32 * i), 32)
        assert ctx['cv_map'].get(_cv_key(got)) == ('parent', i), f'parents({num_children}): out[{i}] = {ctx["cv_map"].get(_cv_key(got))}'
    if num_children % 2 == 1:
        got = _read_bytes(m, Ptr('out', 32 * num_pairs), 32)
        assert ctx['cv_map'].get(_cv_key(got)) == ('child', num_children - 1), (
            f'parents({num_children}): odd carry mismatch ({ctx["cv_map"].get(_cv_key(got))})'
        )


def _verify_chunks_one(prog, num_whole, pblocks, last_len_mode, platform, sha3, sme2_accept):
    """Verify `compress_chunks_parallel` through real compiled code for:
      - `pblocks == 0`: exact `num_whole` whole chunks (`total_len = 1024 * num_whole`),
      - `pblocks in 1..=16`, `last_len_mode == 64`: exact `1024*num_whole + 64*pblocks`,
      - `pblocks in 1..=16`, `last_len_mode == 'sym'`: symbolic `last_len in [1, 63]`!
    Uses exact slice length `total_len` on `Region('input')` so any overread is rejected."""
    key = tuple(BitVec(f'k_{i}', 8) for i in range(32))
    flags = Concat(BitVec('flags_hi', 4), BitVecVal(0, 4))
    counter = BitVec('counter', 64)
    has_partial = pblocks > 0
    out_n = num_whole + (1 if has_partial else 0)
    if not has_partial:
        total_len = BitVecVal(1024 * num_whole, 64)
        last_len = None
        assumptions = []
    elif last_len_mode == 64:
        total_len = BitVecVal(1024 * num_whole + 64 * pblocks, 64)
        last_len = BitVecVal(64, 8)
        assumptions = []
    else:
        ll = BitVec('last_len', 64)
        total_len = simplify(BitVecVal(1024 * num_whole + 64 * (pblocks - 1), 64) + ll)
        last_len = Extract(7, 0, ll)
        assumptions = [UGE(ll, 1), ULE(ll, 63)]

    inp_arr = Array('in_bytes', BitVecSort(64), BitVecSort(8))
    regions = {
        'input': Region('input', total_len, False, lambda o: Select(inp_arr, arm.as_bv(o))),
        'key': Region('key', 32, False, lambda o: key[o]),
        'out': Region('out', 32 * out_n, True, None),
    }
    regions['input'].symbolic_initial = True
    ctx = {
        'key': key, 'flags': flags, 'counter': counter,
        'num_whole': num_whole, 'has_partial': has_partial, 'pblocks': pblocks,
        'total_len': total_len, 'last_len': last_len,
        'platform': platform, 'sme2_accept': sme2_accept,
        'cv_map': {}, 'next_cv': 0, 'sym_copy': {},
    }
    args = [
        Ptr('input', 0), total_len, Ptr('key', 0), counter,
        Concat(BitVec('hi_flags', 32), ZeroExt(24, flags)),
        Concat(BitVec('hi_plat', 32), BitVecVal(platform, 32)),
        Ptr('out', 0),
    ]
    m, ret = _run_walk_assumptions(prog, '_probe_walk_chunks', regions, args, ctx, sha3, assumptions)
    assert _as_int(ret, m) == out_n, f'chunks({num_whole}, pb={pblocks}, ll={last_len_mode}): ret {ret} != {out_n}'
    for i in range(num_whole):
        got = _read_bytes(m, Ptr('out', 32 * i), 32)
        assert ctx['cv_map'].get(_cv_key(got)) == ('node', 0, i), f'chunks: out[{i}] = {ctx["cv_map"].get(_cv_key(got))}'
    if has_partial:
        got = _read_bytes(m, Ptr('out', 32 * num_whole), 32)
        assert ctx['cv_map'].get(_cv_key(got)) == ('partial', num_whole), f'chunks: partial out = {ctx["cv_map"].get(_cv_key(got))}'


def _run_walk_assumptions(prog, entry_sym, regions, args, ctx, sha3, assumptions, busy_init=0,
                          lengths=('last_len',), stop_at_pc=None, resume=None):
    if not assumptions and not lengths:
        return _run_walk(prog, entry_sym, regions, args, ctx, sha3, busy_init=busy_init,
                         stop_at_pc=stop_at_pc, resume=resume)
    orig_init = arm.Machine.__init__

    def _patched_init(self, *a, **kw):
        orig_init(self, *a, **kw)
        self.assumptions = list(assumptions)
        self.lengths = set(lengths)

    arm.Machine.__init__ = _patched_init
    try:
        return _run_walk(prog, entry_sym, regions, args, ctx, sha3, busy_init=busy_init,
                         stop_at_pc=stop_at_pc, resume=resume)
    finally:
        arm.Machine.__init__ = orig_init


def _verify_subtree_or_children_taken(prog, is_subtree, n_chunks, sha3, busy_init, sme2_accept):
    """Verify `PlatformKernels::subtree` / `children` for ALL `ahead : u64` simultaneously."""
    key = tuple(BitVec(f'k_{i}', 8) for i in range(32))
    flags = Concat(BitVec('flags_hi', 4), BitVecVal(0, 4))
    counter = BitVec('counter', 64)
    ahead = BitVec('ahead', 64)
    total_bytes = 1024 * n_chunks
    inp_arr = Array('sub_in', BitVecSort(64), BitVecSort(8))
    out_cvs = 128 if is_subtree else 2
    regions = {
        'input': Region('input', total_bytes, False, lambda o: Select(inp_arr, arm.as_bv(o))),
        'key': Region('key', 32, False, lambda o: key[o]),
        'out': Region('out', 32 * out_cvs, True, None),
    }
    regions['input'].symbolic_initial = True
    ctx = {
        'key': key, 'flags': flags, 'counter': counter,
        'num_whole': n_chunks, 'has_partial': False, 'pblocks': 0,
        'total_len': total_bytes, 'last_len': None,
        'platform': 1, 'sme2_accept': sme2_accept,
        'cv_map': {}, 'next_cv': 0, 'sym_copy': {},
    }
    args = [
        Ptr('input', 0), BitVecVal(total_bytes, 64), ahead,
        Ptr('key', 0), counter, Concat(BitVec('hi_flags', 32), ZeroExt(24, flags)),
        Concat(BitVec('hi_plat', 32), BitVecVal(1, 32)), Ptr('out', 0),
    ]
    sym = '_probe_walk_subtree' if is_subtree else '_probe_walk_children'
    m, ret = _run_walk_assumptions(prog, sym, regions, args, ctx, sha3, [], busy_init=busy_init, lengths=('ahead',))
    assert arm.concrete(m.load(Ptr('busy', 0), 1)) == busy_init, f'{sym}: WORKSPACE_BUSY leaked'
    want_ret = 128 if is_subtree else 1
    assert arm.concrete(ret) == want_ret, f'{sym}(n={n_chunks}): ret {ret} != {want_ret}'
    target_level = (n_chunks // out_cvs).bit_length() - 1
    for i in range(out_cvs):
        got = _read_bytes(m, Ptr('out', 32 * i), 32)
        assert ctx['cv_map'].get(_cv_key(got)) == ('node', target_level, i), (
            f'{sym}(n={n_chunks}, busy={busy_init}, acc={sme2_accept}): out[{i}] = {ctx["cv_map"].get(_cv_key(got))}, want (node, {target_level}, {i})'
        )


def _verify_guard_none(prog, is_subtree):
    """Prove via symbolic DFS that `_probe_walk_subtree` / `_probe_walk_children` returns 0
    with zero writes, untouched Darwin `x18`, restored SP / `x30` / AAPCS64 callee-saved regs
    for EVERY `len: u64` on NEON, and for EVERY non-taken `len: u64` on SME2!"""
    sym = '_probe_walk_subtree' if is_subtree else '_probe_walk_children'
    taken_sizes = {256 * 1024, 512 * 1024, 1024 * 1024} if is_subtree else {
        32 * 1024, 64 * 1024, 128 * 1024, 256 * 1024, 512 * 1024, 1024 * 1024,
    }
    code = prog['code']
    rels = prog['rels']
    start = prog['syms'][sym]
    for platform in (0, 1):
        len_v = BitVec('guard_len', 64)
        assump = [] if platform == 0 else [len_v != BitVecVal(sz, 64) for sz in sorted(taken_sizes)]
        regions = {
            'input': Region('input', 64, False, None),
            'key': Region('key', 32, False, None),
            'out': Region('out', 128 * 32, True, None),
            'stack': Region('stack', 0x4000, True, None),
        }
        m0 = arm.Machine(code, regions)
        m0.assumptions = list(assump)
        m0.x['sp'] = Ptr('stack', 0x3000)
        m0.x[30] = Ptr('ret', 0)
        for r in range(18, 30):
            m0.x[r] = BitVec(f'g_save_x{r}', 64)
        for r in range(8, 16):
            m0.v[r] = [BitVec(f'g_save_v{r}_{j}', 32) for j in range(4)]
        saved_x = {r: m0.x[r] for r in range(18, 30)}
        saved_v = {r: (m0.v[r][0], m0.v[r][1]) for r in range(8, 16)}
        m0.x[0], m0.x[1], m0.x[2] = Ptr('input', 0), len_v, BitVec('ahead', 64)
        m0.x[3], m0.x[4], m0.x[5] = Ptr('key', 0), BitVec('ctr', 64), Concat(BitVec('hi_fl', 32), ZeroExt(24, BitVec('fl', 8)))
        m0.x[6], m0.x[7] = Concat(BitVec('hi_plat', 32), BitVecVal(platform, 32)), Ptr('out', 0)
        work = [(m0, start)]
        leaves = 0
        while work:
            m, pc = work.pop()
            steps = 0
            while True:
                steps += 1
                assert steps < 200, f'{sym}(p={platform}): guard loop did not terminate'
                mnem, ops = code[pc]
                for op in ops:
                    tok = op.strip('[]!').split(',')[0].strip()
                    assert tok not in ('x18', 'w18'), f'{sym}: x18 touched at {pc:#x}'
                if pc in rels:
                    raise AssertionError(f'{sym}(p={platform}): reached taken branch {rels[pc]} under non-taken guard!')
                if mnem == 'ret':
                    assert isinstance(m.x[30], Ptr) and m.x[30].region == 'ret' and m.x[30].offset == 0
                    assert isinstance(m.x['sp'], Ptr) and m.x['sp'].region == 'stack' and _as_int(m.x['sp'].offset) == 0x3000
                    for r, want in saved_x.items():
                        assert _bv_eq(m.x[r], want), f'{sym}: callee x{r} clobbered on None path'
                    for r, (w0, w1) in saved_v.items():
                        assert _bv_eq(m.v[r][0], w0) and _bv_eq(m.v[r][1], w1), f'{sym}: callee d{r} clobbered on None path'
                    ret_v = arm.as_bv(m.x[0]) if is_subtree else Extract(7, 0, arm.as_bv(m.x[0]))
                    assert arm.concrete(ret_v) == 0, f'{sym}(p={platform}): non-zero return {m.x[0]}'
                    assert not m.regions['out'].bytes, f'{sym}(p={platform}): wrote out on None path'
                    leaves += 1
                    break
                if mnem == 'b':
                    pc = int(ops[0].split()[0], 16)
                    continue
                if mnem in ('cbz', 'cbnz', 'tbz', 'tbnz') or mnem.startswith('b.'):
                    cond = _branch_cond(m, mnem, ops)
                    tgt = int(ops[-1].split()[0], 16)
                    for c_expr, nxt_pc in ((cond, tgt), (Not(cond), pc + 4)):
                        s = Solver()
                        for a in m.assumptions:
                            s.add(a)
                        s.add(c_expr)
                        if str(s.check()) != 'unsat':
                            cm = induction.snapshot(m)
                            cm.assumptions = list(m.assumptions) + [c_expr]
                            work.append((cm, nxt_pc))
                    break
                if mnem == 'cmp':
                    w = 32 if ops[0].startswith('w') else 64
                    a = arm.as_bv(m.reg(ops[0]))
                    b = arm.shifted(m, ops[1:], w)
                    if w == 32:
                        a, b = Extract(31, 0, a), Extract(31, 0, b)
                    r = simplify(a - b)
                    m.nzcv = (
                        simplify(Extract(w - 1, w - 1, r) == BitVecVal(1, 1)),
                        simplify(r == BitVecVal(0, w)),
                        simplify(UGE(a, b)),
                        simplify(Extract(w - 1, w - 1, (a ^ b) & (a ^ r)) == BitVecVal(1, 1)),
                    )
                    pc += 4
                elif _step_extra(m, pc, mnem, ops, prog['text']):
                    pc += 4
                else:
                    nxt = arm.step(m, pc, mnem, ops)
                    assert nxt != 'ret'
                    pc = (pc + 4) if nxt is None else nxt
        assert leaves >= 1


def _find_chunkstate_update_call(prog):
    """Locate the unique `bl ChunkState::update` call site inside `compress_chunks_parallel`."""
    fn = [s for s in prog['syms'] if 'compress_chunks_parallel' in s][0]
    start = prog['syms'][fn]
    nexts = [pc for pc in prog['syms'].values() if pc > start]
    end = min(nexts) if nexts else (max(prog['code']) + 4)
    hits = [pc for pc, (k, d, _) in prog['rels'].items()
            if start <= pc < end and k == 'ARM64_RELOC_BRANCH26' and 'ChunkState6update' in d]
    assert len(hits) == 1, f'expected unique ChunkState::update call in compress_chunks_parallel, got {hits}'
    return hits[0]


def _capture_ge16_join_state(prog, num_whole, sha3, sme2_accept, pc_cs):
    """Run real `compress_chunks_parallel` from entry through `Platform::hash_many<1024>`
    and `ChunkState::new` up to `pc_cs` (`bl ChunkState::update`) with symbolic `partial_len in [1, 1023]`."""
    key = tuple(BitVec(f'k_{i}', 8) for i in range(32))
    flags = Concat(BitVec('flags_hi', 4), BitVecVal(0, 4))
    counter = BitVec('counter', 64)
    pl = BitVec('last_len', 64)
    total_len = simplify(BitVecVal(1024 * num_whole, 64) + pl)
    assumptions = [UGE(pl, 1), ULE(pl, 1023)]
    inp_arr = Array('in_bytes', BitVecSort(64), BitVecSort(8))
    regions = {
        'input': Region('input', total_len, False, lambda o: Select(inp_arr, arm.as_bv(o))),
        'key': Region('key', 32, False, lambda o: key[o]),
        'out': Region('out', 32 * (num_whole + 1), True, None),
    }
    regions['input'].symbolic_initial = True
    ctx = {
        'key': key, 'flags': flags, 'counter': counter,
        'num_whole': num_whole, 'has_partial': True, 'pblocks': 0,
        'total_len': total_len, 'last_len': None,
        'platform': 1, 'sme2_accept': sme2_accept,
        'cv_map': {}, 'next_cv': 0, 'sym_copy': {},
    }
    args = [
        Ptr('input', 0), total_len, Ptr('key', 0), counter,
        Concat(BitVec('hi_flags', 32), ZeroExt(24, flags)),
        Concat(BitVec('hi_plat', 32), BitVecVal(1, 32)),
        Ptr('out', 0),
    ]
    m, stop_info = _run_walk_assumptions(
        prog, '_probe_walk_chunks', regions, args, ctx, sha3, assumptions, stop_at_pc=pc_cs,
    )
    # Verify all `num_whole` whole chunks were ALREADY computed and written to `out[0..num_whole]`!
    for i in range(num_whole):
        got = _read_bytes(m, Ptr('out', 32 * i), 32)
        assert ctx['cv_map'].get(_cv_key(got)) == ('node', 0, i), f'ge16 prefix w={num_whole}: out[{i}] mismatch'
    return m, stop_info, ctx, pl


def _generalize_val(v16, v17, w_sym, m16=None, m17=None):
    """Derive exact affine formula `v(w_sym)` from `v16` and `v17` (Ptr or BitVec)."""
    if isinstance(v16, Ptr) and isinstance(v17, Ptr):
        assert v16.region == v17.region, f'region mismatch at join: {v16} vs {v17}'
        off = _generalize_val(arm.as_bv(v16.offset), arm.as_bv(v17.offset), w_sym, m16, m17)
        return Ptr(v16.region, off)
    a16, a17 = arm.as_bv(v16), arm.as_bv(v17)
    c16 = _as_int(a16, m16) if m16 is not None else arm.concrete(a16)
    c17 = _as_int(a17, m17) if m17 is not None else arm.concrete(a17)
    if c16 is not None and c17 is not None:
        a16, a17 = BitVecVal(c16, a16.size()), BitVecVal(c17, a17.size())
    if a16.eq(a17) or hybrid.same(a16, a17):
        return a16
    step = _as_int(simplify(a17 - a16), m16)
    assert step is not None, f'non-affine join state delta: {a16} -> {a17}'
    base = simplify(a16 - BitVecVal(16 * step, a16.size()))
    return simplify(base + BitVecVal(step, a16.size()) * w_sym)


def _subst_val(v_param, w_sym, w_val):
    if isinstance(v_param, Ptr):
        off = _subst_val(arm.as_bv(v_param.offset), w_sym, w_val)
        c = arm.concrete(off)
        return Ptr(v_param.region, c if c is not None else off)
    return simplify(substitute(arm.as_bv(v_param), (w_sym, BitVecVal(w_val, 64))))


def _val_eq(a, b, m):
    if isinstance(a, Ptr) or isinstance(b, Ptr):
        return isinstance(a, Ptr) and isinstance(b, Ptr) and a.region == b.region and _bv_eq(a.offset, b.offset, m)
    return _bv_eq(a, b, m)


def _build_ge16_template(prog, pc_cs):
    """Build exact parametric join state `tpl(w_sym)` at `pc_cs` from `w=16` and `w=17`."""
    m16, info16, _, _ = _capture_ge16_join_state(prog, 16, False, True, pc_cs)
    m17, info17, _, _ = _capture_ge16_join_state(prog, 17, False, True, pc_cs)
    assert info16[0] == info17[0] == pc_cs and info16[1] == info17[1]
    w_sym = BitVec('w_sym', 64)
    live_regs = (0, 1, 2, *range(18, 30))
    reg_tpl = {r: _generalize_val(m16.x[r], m17.x[r], w_sym, m16, m17) for r in live_regs}
    sp_tpl = _generalize_val(m16.x['sp'], m17.x['sp'], w_sym, m16, m17)
    v_tpl = {r: (m16.v[r][0], m16.v[r][1]) for r in range(8, 16)}
    # Every byte written in the active stack frame `[sp, saved_sp)`!
    sp_off = _as_int(m16.x['sp'].offset)
    saved_sp_off = _as_int(info16[4].offset)
    s16 = m16.regions['stack'].bytes
    s17 = m17.regions['stack'].bytes
    # Include all written offsets in `[sp_off, saved_sp_off)` that match structurally (pointer tuples or 8-bit BVs).
    stk_keys = sorted(k for k in (set(s16) | set(s17)) if isinstance(k, int) and sp_off <= k < saved_sp_off)
    # Group 8-byte pointers / 8-byte counter slots vs individual bytes cleanly!
    stk_tpl = {}
    i = 0
    while i < len(stk_keys):
        off = stk_keys[i]
        v1, v2 = s16.get(off), s17.get(off)
        if v1 is None or v2 is None:
            i += 1
            continue
        if isinstance(v1, tuple) and isinstance(v2, tuple) and v1[1] == 0 and v2[1] == 0:
            p_gen = _generalize_val(v1[0], v2[0], w_sym, m16, m17)
            for j in range(8):
                stk_tpl[off + j] = (p_gen, j)
            i += 8
            continue
        # Check if an 8-byte aligned slot forms the `chunk_counter` (`counter + w`) qword!
        if off % 8 == 0 and all(off + j in s16 and off + j in s17 and not isinstance(s16[off + j], tuple) and not isinstance(s17[off + j], tuple) for j in range(8)):
            q16 = simplify(Concat(*reversed([arm.as_bv(s16[off + j]) for j in range(8)])))
            q17 = simplify(Concat(*reversed([arm.as_bv(s17[off + j]) for j in range(8)])))
            if not (q16.eq(q17) or hybrid.same(q16, q17)) and _as_int(simplify(q17 - q16), m16) is not None:
                q_gen = _generalize_val(q16, q17, w_sym, m16, m17)
                for j in range(8):
                    stk_tpl[off + j] = simplify(Extract(8 * j + 7, 8 * j, q_gen))
                i += 8
                continue
        if not isinstance(v1, tuple) and not isinstance(v2, tuple) and (v1.eq(v2) or hybrid.same(v1, v2)):
            stk_tpl[off] = v1
        i += 1
    return {
        'w_sym': w_sym, 'pc_cs': pc_cs, 'call_stack': info16[1],
        'reg_tpl': reg_tpl, 'sp_tpl': sp_tpl, 'v_tpl': v_tpl, 'stk_tpl': stk_tpl,
        'saved_x': info16[2], 'saved_v': info16[3], 'saved_sp': info16[4],
    }


def _prove_ge16_real_suffix_all_partials(prog, tpl):
    """Execute the REAL compiled suffix `[pc_cs .. ret]` (REAL `ChunkState::update` ->
    REAL `ChunkState::output()` -> REAL `c1` -> REAL `out[32*w_sym]` store -> REAL epilogue `ret`)
    across ALL 31 `(pblocks in 1..=16, llm in {64, sym[1..63]})` shapes (= ALL 1,023 partial lengths)
    for symbolic `w_sym in [16, 127]`, with all non-arg caller-saved registers havoced at `pc_cs`!"""
    w_sym = tpl['w_sym']
    pc_cs = tpl['pc_cs']
    key = tuple(BitVec(f'k_{i}', 8) for i in range(32))
    flags = Concat(BitVec('flags_hi', 4), BitVecVal(0, 4))
    counter = BitVec('counter', 64)
    inp_arr = Array('in_bytes', BitVecSort(64), BitVecSort(8))
    pl_sym = BitVec('last_len', 64)

    for pb in range(1, 17):
        for llm in (('sym',) if pb == 16 else (64, 'sym')):
            if llm == 64:
                part_len = BitVecVal(64 * pb, 64)
                last_len = BitVecVal(64, 8)
                assump = [UGE(w_sym, 16), ULE(w_sym, 127)]
            else:
                ll = BitVec('last_len', 64)
                part_len = simplify(BitVecVal(64 * (pb - 1), 64) + ll)
                last_len = Extract(7, 0, ll)
                assump = [UGE(w_sym, 16), ULE(w_sym, 127), UGE(ll, 1), ULE(ll, 63)]
            total_len = simplify(w_sym * BitVecVal(1024, 64) + part_len)
            # Substitute `pl_sym := part_len` into the template registers & stack!
            def _inst(v):
                if isinstance(v, Ptr):
                    return Ptr(v.region, simplify(substitute(arm.as_bv(v.offset), (pl_sym, part_len))))
                if isinstance(v, tuple):
                    return (_inst(v[0]), v[1])
                return simplify(substitute(arm.as_bv(v), (pl_sym, part_len)))

            regions = {
                'input': Region('input', total_len, False, lambda o: Select(inp_arr, arm.as_bv(o))),
                'key': Region('key', 32, False, lambda o: key[o]),
                'out': Region('out', (w_sym + BitVecVal(1, 64)) * BitVecVal(32, 64), True, None),
                'rodata': _make_rodata_region(prog),
                'func': Region('func', max(1, len(prog['func_names'])) * 8, False, None),
                'detected': Region('detected', 4, False, lambda o: BitVecVal(3 if o == 0 else 0, 8)),
                'workspace': Region('workspace', 0x10000, True, lambda o: BitVecVal(0, 8)),
                'busy': Region('busy', 8, True, lambda o: BitVecVal(0, 8)),
                'stack': Region('stack', 0x20000, True, lambda o: BitVec(f'uninit_stk_{o}', 8)),
            }
            regions['input'].symbolic_initial = True
            for off, val in tpl['stk_tpl'].items():
                regions['stack'].bytes[off] = _inst(val)
            m = arm.Machine(prog['code'], regions)
            m._lease_held = [False]
            m.assumptions = list(assump)
            m.lengths = {'w_sym', 'last_len'}
            # Havoc ALL non-arg caller-saved registers so suffix proof cannot rely on any dead scratch reg!
            for r in range(31):
                m.x[r] = BitVec(f'havoc_x{r}', 64)
            for r in range(32):
                m.v[r] = [BitVec(f'havoc_v{r}_{j}', 32) for j in range(4)]
            for r, val in tpl['reg_tpl'].items():
                m.x[r] = _inst(val)
            m.x['sp'] = _inst(tpl['sp_tpl'])
            for r, (v0, v1) in tpl['v_tpl'].items():
                m.v[r] = [v0, v1, BitVec(f'havoc_v{r}_2', 32), BitVec(f'havoc_v{r}_3', 32)]
            ctx = {
                'key': key, 'flags': flags, 'counter': counter,
                'num_whole': w_sym, 'has_partial': True, 'pblocks': pb,
                'total_len': total_len, 'last_len': last_len,
                'platform': 1, 'sme2_accept': True,
                'cv_map': {}, 'next_cv': 0, 'sym_copy': {},
            }
            resume = (m, pc_cs, list(tpl['call_stack']), tpl['saved_x'], tpl['saved_v'], tpl['saved_sp'])
            m_end, ret = _run_walk(prog, '_probe_walk_chunks', {}, [], ctx, False, resume=resume)
            assert arm.holds(m_end, arm.as_bv(ret) == w_sym + BitVecVal(1, 64)), f'ge16 suffix ret mismatch: {ret}'
            # Verify `out` received EXACTLY 32 bytes at `32 * w_sym + j` (`j = 0..31`) holding `('partial', 'w_sym')`!
            out_reg = m_end.regions['out']
            assert len(out_reg.bytes) == 32, f'ge16 suffix wrote {len(out_reg.bytes)} bytes to out (want 32)'
            # Try both canonical `32 * w_sym` and `w_sym << 5` keys (both mathematically identical).
            got = None
            for base_off in (simplify(w_sym * BitVecVal(32, 64)), simplify(w_sym << BitVecVal(5, 64))):
                offs = [arm.key(simplify(base_off + BitVecVal(j, 64))) for j in range(32)]
                if all(o in out_reg.bytes for o in offs):
                    got = tuple(out_reg.bytes[o] for o in offs)
                    break
            assert got is not None, f'ge16 suffix: out bytes not at 32*w_sym ({list(out_reg.bytes)[:3]})'
            assert ctx['cv_map'].get(_cv_key(got)) == ('partial', 'w_sym'), (
                f'ge16 suffix pb={pb} llm={llm}: out[w_sym] = {ctx["cv_map"].get(_cv_key(got))}'
            )


def _verify_ge16_prefix_matches_tpl(prog, tpl, num_whole, sha3, sme2_accept):
    """Run real `compress_chunks_parallel` from entry to `pc_cs` and prove exact bit-for-bit
    live register + stack state isomorphism with `tpl(num_whole)`!"""
    m, info, _, _ = _capture_ge16_join_state(prog, num_whole, sha3, sme2_accept, tpl['pc_cs'])
    w_sym = tpl['w_sym']
    assert info[0] == tpl['pc_cs'] and info[1] == tpl['call_stack']
    assert _val_eq(m.x['sp'], _subst_val(tpl['sp_tpl'], w_sym, num_whole), m), f'w={num_whole}: sp mismatch at join'
    for r, val in tpl['reg_tpl'].items():
        want = _subst_val(val, w_sym, num_whole)
        assert _val_eq(m.x[r], want, m), f'w={num_whole}: x{r} mismatch at join ({m.x[r]} vs {want})'
    for r, (v0, v1) in tpl['v_tpl'].items():
        assert _bv_eq(m.v[r][0], v0, m) and _bv_eq(m.v[r][1], v1, m), f'w={num_whole}: d{r} mismatch at join'
    stk = m.regions['stack'].bytes
    for off, val in tpl['stk_tpl'].items():
        assert off in stk, f'w={num_whole}: missing stack byte {off} at join'
        got = stk[off]
        if isinstance(val, tuple):
            want_p = _subst_val(val[0], w_sym, num_whole)
            assert isinstance(got, tuple) and got[1] == val[1] and _val_eq(got[0], want_p, m), (
                f'w={num_whole}: stack ptr mismatch at {off}'
            )
        else:
            want_b = _subst_val(val, w_sym, num_whole)
            assert not isinstance(got, tuple) and _bv_eq(got, want_b, m), (
                f'w={num_whole}: stack byte mismatch at {off}'
            )


def _branch_cond(m, mnem, ops):
    if mnem in ('cbz', 'cbnz'):
        w = 32 if ops[0].startswith('w') else 64
        v = arm.as_bv(m.reg(ops[0]))
        if w == 32:
            v = Extract(31, 0, v)
        return (v == BitVecVal(0, w)) if mnem == 'cbz' else (v != BitVecVal(0, w))
    if mnem in ('tbz', 'tbnz'):
        v = arm.as_bv(m.reg(ops[0]))
        bit = arm.imm(ops[1])
        b = Extract(bit, bit, v)
        return (b == BitVecVal(0, 1)) if mnem == 'tbz' else (b == BitVecVal(1, 1))
    return _eval_cond(m, mnem[2:])


def _walk_worker(item):
    kind = item[0]
    if kind == 'parents':
        _, prog, ns, platform = item
        for n in ns:
            if platform == 0:
                for sha3 in (False, True):
                    _verify_parents_one(prog, n, 0, sha3, True)
            else:
                for sha3 in (False, True):
                    _verify_parents_one(prog, n, 1, sha3, True)
                if n >= 32:
                    for sha3 in (False, True):
                        _verify_parents_one(prog, n, 1, sha3, False)
        return ('parents', platform, len(ns))
    if kind == 'chunks':
        _, prog, wholes, platform, mode = item
        count = 0
        for w in wholes:
            # Exact whole-only (`partial == 0`)
            if w > 0:
                for sha3 in (False, True):
                    _verify_chunks_one(prog, w, 0, 0, platform, sha3, True)
                    count += 1
                    if platform == 1 and w >= 16:
                        _verify_chunks_one(prog, w, 0, 0, platform, sha3, False)
                        count += 1
            max_w = 16 if platform == 0 else 128
            if w < max_w:
                for pb in range(1, 17):
                    for llm in (('sym',) if pb == 16 else (64, 'sym')):
                        for sha3 in (False, True):
                            _verify_chunks_one(prog, w, pb, llm, platform, sha3, True)
                            count += 1
                            if platform == 1 and w >= 16:
                                _verify_chunks_one(prog, w, pb, llm, platform, sha3, False)
                                count += 1
        return ('chunks', platform, count)
    if kind == 'chunks_ge16_prefix':
        _, prog, wholes, pc_cs = item
        tpl = _build_ge16_template(prog, pc_cs)
        count = 0
        for w in wholes:
            # Whole-only (`partial == 0`): full execution
            for sha3 in (False, True):
                _verify_chunks_one(prog, w, 0, 0, 1, sha3, True)
                _verify_chunks_one(prog, w, 0, 0, 1, sha3, False)
                count += 2
            # Partial (`partial in 1..=1023`): prefix `entry -> pc_cs` exact state isomorphism with `tpl(w)`!
            if w < 128:
                for sha3 in (False, True):
                    _verify_ge16_prefix_matches_tpl(prog, tpl, w, sha3, True)
                    _verify_ge16_prefix_matches_tpl(prog, tpl, w, sha3, False)
                    count += 2
        return ('chunks_ge16_prefix', count)
    if kind == 'flat_one':
        _, prog, is_subtree, n_chunks, sha3, busy_init, sme2_accept = item
        _verify_subtree_or_children_taken(prog, is_subtree, n_chunks, sha3, busy_init, sme2_accept)
        return ('flat', 'subtree' if is_subtree else 'children', n_chunks, sha3, busy_init, sme2_accept)
    raise AssertionError(f'unknown walk worker item: {kind}')


def check_walk_shims(obj, jobs=1):
    """Verify all four compiled `PlatformKernels` shims for `Walk.Batches`."""
    entries = ['_probe_walk_parents', '_probe_walk_chunks', '_probe_walk_subtree', '_probe_walk_children']
    prog = load_walk_program(obj, entries)

    # 1. Symbolic universal `None`-guard proofs for `subtree` and `children`!
    _verify_guard_none(prog, True)
    _verify_guard_none(prog, False)

    # 2. Prove the real compiled `ChunkState::update -> output -> c1 -> ret` suffix ONCE
    #    for symbolic `w_sym in [16, 127]` across ALL 31 partial shapes (`1..=1023 B`)!
    pc_cs = _find_chunkstate_update_call(prog)
    tpl = _build_ge16_template(prog, pc_cs)
    _prove_ge16_real_suffix_all_partials(prog, tpl)

    # 3. Build parallel worklist covering EVERY legal input shape (100% exhaustive!):
    items = []
    # Flat subtree (256, 512, 1024) and children (32, 64, 128, 256, 512, 1024) for ALL `ahead : u64`!
    for is_sub, ns in ((True, (1024, 512, 256)), (False, (1024, 512, 256, 128, 64, 32))):
        for n in ns:
            items.append(('flat_one', prog, is_sub, n, False, 0, True))
            for sha3 in (False, True):
                items.append(('flat_one', prog, is_sub, n, sha3, 0, False))
                items.append(('flat_one', prog, is_sub, n, sha3, 1, True))
    # Parents: NEON 2..=32, SME2 2..=256
    items.append(('parents', prog, list(range(2, 33)), 0))
    for lo in range(2, 257, 16):
        items.append(('parents', prog, list(range(lo, min(257, lo + 16))), 1))
    # Chunks: NEON 0..=16 (all 16,384 lengths), SME2 0..=15 (all 16,383 lengths) + 16..=128 (all 114,689 lengths)!
    for lo in range(0, 17, 2):
        items.append(('chunks', prog, list(range(lo, min(17, lo + 2))), 0, 'all'))
    for lo in range(0, 16, 2):
        items.append(('chunks', prog, list(range(lo, min(16, lo + 2))), 1, 'all'))
    for lo in range(16, 129, 16):
        items.append(('chunks_ge16_prefix', prog, list(range(lo, min(129, lo + 16))), pc_cs))

    results = list(workers.each(_walk_worker, items, jobs))
    return results
