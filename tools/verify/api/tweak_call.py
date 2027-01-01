"""Release-archive packed-tweak kernel loop-induction proofs and compiled
`hash_packed_tweak_groups<N, OUT>` symbolic verification for `Tweak.Groups`.

Discharges `Tweak.Groups` on AArch64 Darwin against compiled release machine code:
1. All 10 release-archive packed-tweak kernels (`neon_x4_packed_tweak{16,32,64}`,
   `neon_p11_packed_tweak{16,32,64}`, `sme2_packed_tweak{16,32,64}`, and
   `sme2_packed_tweak64_h19`) across both `OUT = 16` (`trunc16`) and `OUT = 32`
   (20 proofs) for arbitrary `groups ∈ [1, 2^40]` via symbolic loop induction
   (`induction.py`), plus `groups == 0` zero-write checks and SME2 `SVL != 16`
   early-exit zero-write rejection proofs.
2. All 6 compiled `hash_packed_tweak_groups<N, OUT>` specializations (`N ∈ {16,32,64}`,
   `OUT ∈ {16,32}`) and all 12 compiled `packed_tweak_tail<N, OUT, {4,11}>` helpers
   across arbitrary symbolic `total ∈ [1, 2^40]`, both AArch64 platforms (`NEON`,
   `SME2`), and both SME2 accept (`SVL == 16`) and decline (`SVL != 16`) branches.
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import aarch64 as arm
import induction
import lean_spec as spec
import prove_hybrid as hybrid
import sme
import workers
from aarch64 import Ptr, Region, Unproved
from z3 import (
    And, Array, BitVec, BitVecSort, BitVecVal, Concat, Extract, If, Int, IntVal,
    Lambda, Not, Or, Select, Solver, UGE, UGT, ULE, ULT, ZeroExt,
    is_and, is_app_of, is_bv, is_bv_value, is_eq, is_false, is_not, is_or, is_true,
    sat, simplify, substitute, unsat,
    Z3_OP_BADD, Z3_OP_BSUB, Z3_OP_BMUL, Z3_OP_BSHL, Z3_OP_BLSHR, Z3_OP_BAND,
    Z3_OP_BNEG, Z3_OP_CONCAT, Z3_OP_EXTRACT, Z3_OP_ZERO_EXT, Z3_OP_ULEQ,
    Z3_OP_ULT, Z3_OP_UGEQ, Z3_OP_UGT, Z3_OP_ITE, Z3_OP_UNINTERPRETED, Z3_OP_DISTINCT,
)

# Probe entry points exposing all 6 `(N, OUT)` specializations of `hash_packed_tweak_groups`.
PROBE_TWEAK_GROUPS = '''
#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_tweak_groups_NN_OO(
    inputs: *const [u8; NN],
    counters: *const u64,
    len: usize,
    key: &CVWords,
    flags: u8,
    outputs: *mut [u8; OO],
    platform: u8,
) -> usize {
    let p = if platform == 0 { Platform::NEON } else { Platform::SME2 };
    // Sound: probe caller supplies `len` lanes in `inputs`, `counters`, and `outputs`.
    unsafe {
        hash_packed_tweak_groups::<NN, OO>(
            core::slice::from_raw_parts(inputs, len),
            core::slice::from_raw_parts(counters, len),
            key,
            flags,
            core::slice::from_raw_parts_mut(outputs, len),
            p,
        )
    }
}
'''

# `(entry, stop, nbytes, lanes_per_group, is_sme2)` for all 10 AArch64 packed-tweak kernels.
TWEAK_KERNEL_SPECS = (
    ('_blake3_servil_neon_x4_packed_tweak16', '_blake3_servil_neon_x4_end', 16, 4, False),
    ('_blake3_servil_neon_x4_packed_tweak32', '_blake3_servil_neon_x4_end', 32, 4, False),
    ('_blake3_servil_neon_x4_packed_tweak64', '_blake3_servil_neon_x4_end', 64, 4, False),
    ('_blake3_servil_neon_p11_packed_tweak16', '_blake3_servil_neon_p11_packed_tweak16_end', 16, 11, False),
    ('_blake3_servil_neon_p11_packed_tweak32', '_blake3_servil_neon_p11_packed_tweak32_end', 32, 11, False),
    ('_blake3_servil_neon_p11_packed_tweak64', '_blake3_servil_neon_p11_packed_tweak64_end', 64, 11, False),
    ('_blake3_servil_sme2_packed_tweak16', '_blake3_servil_sme2_packed_tweak16_end', 16, 16, True),
    ('_blake3_servil_sme2_packed_tweak32', '_blake3_servil_sme2_packed_tweak32_end', 32, 16, True),
    ('_blake3_servil_sme2_packed_tweak64', '_blake3_servil_sme2_packed_tweak64_end', 64, 16, True),
    ('_blake3_servil_sme2_packed_tweak64_h19', '_blake3_servil_sme2_packed_tweak64_h19_end', 64, 19, True),
)

KERNEL_INFO = {name: (nb, lpg, is_sme) for name, _, nb, lpg, is_sme in TWEAK_KERNEL_SPECS}
MAX_GROUPS = 1 << 40


def _find_loop_head(image, name):
    back = [int(ops[0].split()[0], 16) for pc, (mnem, ops) in sorted(image.code.items())
            if mnem == 'b.ne' and int(ops[0].split()[0], 16) < pc and int(ops[0].split()[0], 16) in image.code]
    assert back, (name, 'missing outer group-loop backward branch')
    return back[-1]


def _prove_zero_and_svl_reject(image, name, stop, trunc16, is_sme2):
    """Prove `groups == 0` writes zero output bytes and preserves ABI; for SME2 kernels,
    also prove `SVL != 16` (`svl ∈ {4, 8, 32, 64}`) exits early returning `svl != 16` with
    zero reads/writes and streaming/ZA disabled (with symbolic upper 32 bits on `u32` flags)."""
    flags = BitVec('flags', 8)
    hi_rf = BitVec('hi_rf', 32)
    fl64 = Concat(hi_rf, ZeroExt(24, flags) | BitVecVal(0x100 if trunc16 else 0, 32))
    key = hybrid.byte_symbols('key', 32)
    # 1. `groups == 0`: zero-sized input/counters/out regions forbid any read or write.
    regions = {
        'input': Region('input', 0, False, None),
        'key': Region('key', 32, False, lambda o: key[o]),
        'out': Region('out', 0, True, None),
        'counters': Region('counters', 0, False, None),
    }
    s = hybrid.Setup(image, name, stop, regions)
    m = s.m
    if is_sme2:
        m.x[0], m.x[1], m.x[2], m.x[3], m.x[4], m.x[5] = (
            Ptr('input', 0), Ptr('key', 0), fl64, Ptr('out', 0), BitVecVal(0, 64), Ptr('counters', 0)
        )
    else:
        m.x[0], m.x[1], m.x[2], m.x[3], m.x[4], m.x[5] = (
            Ptr('input', 0), BitVecVal(0, 64), Ptr('key', 0), fl64, Ptr('out', 0), Ptr('counters', 0)
        )
    s.run_and_check_abi()
    assert not m.regions['out'].bytes, f'{name}: wrote output on groups=0'
    if is_sme2:
        assert not m.streaming and m.za is None, f'{name}: SME state left on for groups=0'
        # 2. `SVL != 16`: even with arbitrary non-zero `groups`, returns `bad_svl != 16` with 0 writes.
        orig_lanes = sme.LANES
        try:
            for bad_svl in (4, 8, 32, 64):
                sme.LANES = bad_svl
                s2 = hybrid.Setup(image, name, stop, {
                    'input': Region('input', 0, False, None),
                    'key': Region('key', 0, False, None),
                    'out': Region('out', 0, True, None),
                    'counters': Region('counters', 0, False, None),
                })
                m2 = s2.m
                m2.x[0], m2.x[1], m2.x[2], m2.x[3], m2.x[4], m2.x[5] = (
                    Ptr('input', 0), Ptr('key', 0), fl64, Ptr('out', 0), BitVec('g_any', 64), Ptr('counters', 0)
                )
                s2.run_and_check_abi()
                assert arm.concrete(m2.x[0]) == bad_svl != 16, (name, bad_svl, m2.x[0])
                assert not m2.regions['out'].bytes and not m2.streaming and m2.za is None
        finally:
            sme.LANES = orig_lanes


def prove_tweak_kernel_every(image, name, stop, nbytes, lpg, trunc16, is_sme2):
    """Prove release-archive packed-tweak kernel equal to C2SP BLAKE3 for ALL
    `groups ∈ [0, 2^40]` via symbolic loop induction (`induction.py`), plus `SVL != 16`
    early-exit zero-write rejection on SME2."""
    _prove_zero_and_svl_reject(image, name, stop, trunc16, is_sme2)
    out_stride = 16 if trunc16 else 32
    out_words = 4 if trunc16 else 8
    g, k = BitVec('len_groups', 64), BitVec('len_k', 64)
    inp_arr = Array('in_arr', BitVecSort(64), BitVecSort(8))
    ctr_arr = Array('ctr_arr', BitVecSort(64), BitVecSort(8))
    key = hybrid.byte_symbols('key', 32)
    in_byte = lambda o: Select(inp_arr, arm.as_bv(o))
    ctr_byte = lambda o: Select(ctr_arr, arm.as_bv(o))
    regions = {
        'input': Region('input', g * (lpg * nbytes), False, in_byte),
        'key': Region('key', 32, False, lambda o: key[o]),
        'out': Region('out', g * (lpg * out_stride), True, None),
        'counters': Region('counters', g * (lpg * 8), False, ctr_byte),
    }
    regions['input'].symbolic_initial = True
    regions['counters'].symbolic_initial = True
    s = hybrid.Setup(image, name, stop, regions)
    m = s.m
    m.lengths = {'len_groups', 'len_k'}
    # Prove prologue `s.entry -> head` for ALL `g >= 1` (including `g == 1`!).
    m.assumptions = [UGE(g, 1), ULE(g, MAX_GROUPS)]
    flags = BitVec('flags', 8)
    hi_rf = BitVec('hi_rf', 32)
    fl64 = Concat(hi_rf, ZeroExt(24, flags) | BitVecVal(0x100 if trunc16 else 0, 32))
    if is_sme2:
        m.x[0], m.x[1], m.x[2], m.x[3], m.x[4], m.x[5] = (
            Ptr('input', 0), Ptr('key', 0), fl64, Ptr('out', 0), g, Ptr('counters', 0)
        )
    else:
        m.x[0], m.x[1], m.x[2], m.x[3], m.x[4], m.x[5] = (
            Ptr('input', 0), g, Ptr('key', 0), fl64, Ptr('out', 0), Ptr('counters', 0)
        )
    head = _find_loop_head(image, name)
    kw = [simplify(w) for w in spec.words(key)]
    zero = BitVecVal(0, 8)
    bl = BitVecVal(nbytes, 32)
    f32 = ZeroExt(24, flags)
    is_sep_h19 = (lpg == 19)
    out_shift = 8 if trunc16 else 9

    def check_group(mach, kval):
        out = mach.regions['out']
        grp = arm.as_bv(kval)
        if is_sep_h19:
            lanes = (
                [(grp * 1024 + i * 64, grp * 128 + i * 8, grp * (16 * out_stride) + i * out_stride) for i in range(16)]
                + [((g << 10) + grp * 192 + j * 64, (g << 7) + grp * 24 + j * 8,
                    (g << out_shift) + grp * (3 * out_stride) + j * out_stride) for j in range(3)]
            )
        else:
            lanes = [
                (grp * (lpg * nbytes) + lane * nbytes, grp * (lpg * 8) + lane * 8,
                 grp * (lpg * out_stride) + lane * out_stride)
                for lane in range(lpg)
            ]
        keys = set()
        for in_base, ctr_base, out_base in lanes:
            padded = [in_byte(in_base + j) for j in range(nbytes)] + [zero] * (64 - nbytes)
            ctr = Concat(*reversed([ctr_byte(ctr_base + j) for j in range(8)]))
            want = spec.compress(kw, spec.words(padded), ctr, bl, f32)[:out_words]
            offs = [arm.key(out_base + j) for j in range(out_stride)]
            keys.update(offs)
            if any(o not in out.bytes for o in offs):
                raise Unproved(f'{name}: lane out={out_base} not wholly written')
            got = spec.words([out.bytes[o] for o in offs])
            for wi in range(out_words):
                if not hybrid.same(got[wi], want[wi]):
                    raise Unproved(f'{name}: lane out={out_base} w{wi} differs')
        if set(out.bytes) != keys:
            raise Unproved(f'{name}: wrote bytes outside group')

    s0 = induction.run_to(m, s.entry, head)
    assert not s0.regions['out'].bytes, f'{name}: wrote before loop'
    s0_for_step = induction.snapshot(s0)
    s0_for_step.assumptions = [UGE(g, 2), ULE(g, MAX_GROUPS)]
    s1 = induction.run_to(s0_for_step, head, head)
    check_group(s1, 0)
    gen = induction.Generalized(s0, s1, k)
    if is_sme2 and not is_sep_h19 and s0.za is not None:
        idx = BitVec('in_idx', 64)
        shifted = Lambda([idx], Select(inp_arr, idx + (lpg * nbytes) * k))
        for tile, rows in enumerate(s0.za):
            for row, values in enumerate(rows):
                for lane, value in enumerate(values):
                    if inp_arr.decl().name() in arm.term_symbols(value):
                        gen.za[tile][row][lane] = simplify(substitute(value, (inp_arr, shifted)))
    bad = induction.mismatches(s0, gen, BitVecVal(0, 64))
    assert not bad, f'{name}: invariant mismatch at {bad}'

    def check_step(endm, how):
        check_group(endm, k)
        if how == 'return':
            assert arm.holds(endm, g == k + 1), f'{name}: early exit before last group'
            if is_sme2:
                assert arm.concrete(endm.x[0]) == 16, f'{name}: expected return 16, got {endm.x[0]}'
                assert not endm.streaming and endm.za is None, f'{name}: SME state left on'
            hybrid.check_abi(endm)

    kinds = induction.loop_step(gen, s0, k, [UGE(g, 1), ULE(g, MAX_GROUPS), ULT(k, g)], head, check_step)
    assert kinds['head'] >= 1 and kinds['return'] >= 1, (name, kinds)
    return f"head={kinds['head']},ret={kinds['return']}"


_MAGIC_DIVS = {}


def check_magic_div(magic, shift):
    """Verify via exact integer arithmetic that `floor(x * magic / 2^(64+shift)) == floor(x / d)`
    for EVERY integer `0 <= x <= MAX_GROUPS` (`2^40`), returning the unique divisor `2 <= d <= MAX_GROUPS`."""
    assert isinstance(shift, int) and 0 <= shift < 64, ('invalid shift', shift)
    assert isinstance(magic, int) and 0 < magic < (1 << 64), ('invalid magic', hex(magic) if isinstance(magic, int) else magic)
    key = (magic, shift)
    if key in _MAGIC_DIVS:
        return _MAGIC_DIVS[key]
    scale = 1 << (64 + shift)
    d = round(scale / magic)
    assert 2 <= d <= MAX_GROUPS, (hex(magic), shift, d)
    assert d * magic >= scale, (hex(magic), shift, d, 'magic underestimates')
    assert (d * magic - scale) * (MAX_GROUPS // d) + (d - 1) * magic < scale, (hex(magic), shift, d, 'magic overestimates')
    _MAGIC_DIVS[key] = d
    return d


def _bv_to_lia(expr, env, extra):
    """Exact modular-integer translation of bitvector arithmetic into Z3 LIA
    (bit-for-bit sound; returns None on any unsupported op or arity so callers fall back to Z3 BV)."""
    expr = simplify(expr)
    if is_true(expr):
        return True
    if is_false(expr):
        return False
    if is_not(expr):
        if expr.num_args() != 1:
            return None
        a = _bv_to_lia(expr.arg(0), env, extra)
        return None if a is None else Not(a)
    if is_and(expr):
        xs = [_bv_to_lia(c, env, extra) for c in expr.children()]
        return None if (not xs or any(x is None for x in xs)) else And(*xs)
    if is_or(expr):
        xs = [_bv_to_lia(c, env, extra) for c in expr.children()]
        return None if (not xs or any(x is None for x in xs)) else Or(*xs)
    if is_app_of(expr, Z3_OP_ITE):
        if expr.num_args() != 3:
            return None
        c, t, e = (_bv_to_lia(expr.arg(i), env, extra) for i in range(3))
        return None if any(x is None for x in (c, t, e)) else If(c, t, e)
    if is_eq(expr) or is_app_of(expr, Z3_OP_DISTINCT):
        if expr.num_args() != 2:
            return None
        a, b = _bv_to_lia(expr.arg(0), env, extra), _bv_to_lia(expr.arg(1), env, extra)
        if a is None or b is None:
            return None
        return (a == b) if is_eq(expr) else (a != b)
    for op, fn in ((Z3_OP_ULEQ, lambda a, b: a <= b), (Z3_OP_ULT, lambda a, b: a < b),
                   (Z3_OP_UGEQ, lambda a, b: a >= b), (Z3_OP_UGT, lambda a, b: a > b)):
        if is_app_of(expr, op):
            if expr.num_args() != 2:
                return None
            a, b = _bv_to_lia(expr.arg(0), env, extra), _bv_to_lia(expr.arg(1), env, extra)
            return None if (a is None or b is None) else fn(a, b)
    if not is_bv(expr):
        return None
    w = expr.size()
    mod = 1 << w
    if is_bv_value(expr):
        return IntVal(expr.as_long())
    if expr.num_args() == 0 and is_app_of(expr, Z3_OP_UNINTERPRETED):
        key = (expr.decl().name(), w)
        if key not in env:
            v = Int(f'i_{key[0]}_{w}')
            env[key] = v
            extra.extend([v >= 0, v < mod])
        return env[key]
    if is_app_of(expr, Z3_OP_BADD):
        xs = [_bv_to_lia(c, env, extra) for c in expr.children()]
        return None if (not xs or any(x is None for x in xs)) else sum(xs[1:], xs[0]) % mod
    if is_app_of(expr, Z3_OP_BSUB):
        if expr.num_args() != 2:
            return None
        a, b = _bv_to_lia(expr.arg(0), env, extra), _bv_to_lia(expr.arg(1), env, extra)
        return None if (a is None or b is None) else (a - b) % mod
    if is_app_of(expr, Z3_OP_BNEG):
        if expr.num_args() != 1:
            return None
        a = _bv_to_lia(expr.arg(0), env, extra)
        return None if a is None else (-a) % mod
    if is_app_of(expr, Z3_OP_BMUL):
        # Handle n-ary flattened `bvmul`: fold all constant factors, require at most 1 non-constant child.
        coeff = 1
        var_child = None
        for ch in expr.children():
            if is_bv_value(ch):
                coeff = (coeff * ch.as_long()) % mod
            elif var_child is None:
                var_child = ch
            else:
                return None
        if var_child is None:
            return IntVal(coeff)
        vv = _bv_to_lia(var_child, env, extra)
        return None if vv is None else (coeff * vv) % mod
    if is_app_of(expr, Z3_OP_BSHL) and expr.num_args() == 2 and is_bv_value(expr.arg(1)):
        va = _bv_to_lia(expr.arg(0), env, extra)
        sh = expr.arg(1).as_long()
        return None if va is None else (IntVal(0) if sh >= w else (va * (1 << sh)) % mod)
    if is_app_of(expr, Z3_OP_BLSHR) and expr.num_args() == 2 and is_bv_value(expr.arg(1)):
        va = _bv_to_lia(expr.arg(0), env, extra)
        sh = expr.arg(1).as_long()
        return None if va is None else (IntVal(0) if sh >= w else va / (1 << sh))
    if is_app_of(expr, Z3_OP_BAND) and expr.num_args() == 2 and (is_bv_value(expr.arg(1)) or is_bv_value(expr.arg(0))):
        v_expr, m_expr = (expr.arg(0), expr.arg(1)) if is_bv_value(expr.arg(1)) else (expr.arg(1), expr.arg(0))
        mask = m_expr.as_long()
        va = _bv_to_lia(v_expr, env, extra)
        if va is None:
            return None
        if mask == 0:
            return IntVal(0)
        if (mask & (mask + 1)) == 0:
            return va % (mask + 1)
        inv = ((1 << w) - 1) ^ mask
        if (inv & (inv + 1)) == 0:
            k = inv + 1
            return (va / k) * k
        return None
    if is_app_of(expr, Z3_OP_ZERO_EXT) and expr.num_args() == 1:
        return _bv_to_lia(expr.arg(0), env, extra)
    if is_app_of(expr, Z3_OP_EXTRACT) and expr.num_args() == 1:
        hi, lo = expr.params()
        va = _bv_to_lia(expr.arg(0), env, extra)
        return None if va is None else (va / (1 << lo)) % (1 << (hi - lo + 1))
    if is_app_of(expr, Z3_OP_CONCAT):
        acc, shift = IntVal(0), 0
        for ch in reversed(expr.children()):
            vc = _bv_to_lia(ch, env, extra)
            if vc is None:
                return None
            acc = acc + vc * (1 << shift)
            shift += ch.size()
        return acc
    return None


def z3_holds(conds, prop):
    env, extra = {}, []
    lia_c = [_bv_to_lia(c, env, extra) for c in conds]
    lia_p = _bv_to_lia(prop, env, extra)
    if lia_p is not None and all(c is not None for c in lia_c):
        sl = Solver()
        sl.set(timeout=5000)
        sl.add(*extra, *lia_c, Not(lia_p))
        r = sl.check()
        if r == unsat:
            return True
        if r == sat:
            return False
    s = Solver()
    s.set(timeout=5000)
    s.add(*conds, Not(prop))
    return s.check() == unsat


def z3_sat(conds):
    env, extra = {}, []
    lia_c = [_bv_to_lia(c, env, extra) for c in conds]
    if all(c is not None for c in lia_c):
        sl = Solver()
        sl.set(timeout=5000)
        sl.add(*extra, *lia_c)
        r = sl.check()
        if r in (sat, unsat):
            return r == sat
    s = Solver()
    s.set(timeout=5000)
    s.add(*conds)
    return s.check() == sat


def _check_sp_aligned(m, where):
    sp = m.x['sp']
    assert isinstance(sp, Ptr) and sp.region == 'stack', (where, 'non-stack sp', sp)
    off = sp.offset if isinstance(sp.offset, int) else arm.concrete(sp.offset)
    assert off is not None and off % 16 == 0, (where, f'misaligned sp offset {sp.offset!r}')


def _check_ret_x30(op, operands, where):
    if op == 'ret':
        assert not operands or operands == ['x30'], (where, f'non-x30 return `{op} {", ".join(operands)}`')


_X18_RE = re.compile(r'\b[xw]18\b')


def _check_no_x18(op, operands, where):
    assert not _X18_RE.search(', '.join(operands)), (where, f'Darwin reserved register x18/w18 referenced by `{op} {", ".join(operands)}`')


def _same_bytes(got, want, label):
    assert len(got) == len(want), (label, len(got), len(want))
    assert all(not isinstance(b, Ptr) for b in got), (label, 'pointer in byte slice')
    diffs = [g != w for g, w in zip(got, want) if not g.eq(w)]
    if not diffs:
        return
    s = Solver()
    s.set(timeout=5000)
    s.add(Or(*diffs))
    assert s.check() == unsat, label


def _same_bv(got, want, label):
    assert not isinstance(got, Ptr), (label, got)
    if got.eq(want):
        return
    s = Solver()
    s.set(timeout=5000)
    s.add(got != want)
    assert s.check() == unsat, label


def _disjoint_range(a, alen, b, blen, label):
    if a.region == b.region:
        assert a.offset + alen <= b.offset or b.offset + blen <= a.offset, (label, a, alen, b, blen)


def prove_tweak_tail_fn(code, rels, start, nbytes, out_bytes, width, kernel_sym):
    """Prove `packed_tweak_tail<N, OUT, W>` for EVERY concrete `rem ∈ 1..W-1`:
    exact copy of `inputs[0..rem]` and `counters[0..rem]`, zero-fill of `rem..W`,
    disjoint stack buffers, `groups == 1` call to `kernel_sym`, exact writeback
    of `pad_out[0..rem]` to `outputs[0..rem]`, Darwin `x18`, 16-byte SP alignment,
    and full AAPCS64 callee-saved restoration."""
    flags8 = BitVec('flags', 8)
    hi_rf = BitVec('tail_hi_rf', 32)
    want_rf = ZeroExt(24, flags8 | BitVecVal(11, 8)) | BitVecVal(0x100 if out_bytes == 16 else 0, 32)
    key_bytes = [BitVec(f'tk_{i}', 8) for i in range(32)]
    in_bytes = [BitVec(f'ti_{i}', 8) for i in range(width * nbytes)]
    ctr_bytes = [BitVec(f'tc_{i}', 8) for i in range(width * 8)]
    pad_dig = [BitVec(f'td_{i}', 8) for i in range(width * out_bytes)]
    saved_x = {r: BitVec(f'tsx{r}', 64) for r in range(18, 30)}
    caller_x = {i: BitVec(f'tcx{i}', 64) for i in range(18)}
    init_v = {i: [BitVec(f'tv{i}_{j}', 32) for j in range(4)] for i in range(32)}

    for rem in range(1, width):
        stack = Region('stack', 8192, True, None, alignment=16)
        inp = Region('inputs', rem * nbytes, False, lambda o, ib=in_bytes: ib[o], alignment=1)
        ctr = Region('counters', rem * 8, False, lambda o, cb=ctr_bytes: cb[o], alignment=8)
        key = Region('key', 32, False, lambda o, kb=key_bytes: kb[o], alignment=4)
        out = Region('outputs', rem * out_bytes, True, None, alignment=1)
        m = arm.Machine(code, {'stack': stack, 'inputs': inp, 'counters': ctr, 'key': key, 'outputs': out})
        m.x = dict(caller_x)
        m.x[0] = Ptr('fn:' + kernel_sym, 0)
        m.x[1] = Ptr('inputs', 0)
        m.x[2] = BitVecVal(rem, 64)
        m.x[3] = Ptr('counters', 0)
        m.x[4] = BitVecVal(rem, 64)
        m.x[5] = Ptr('key', 0)
        m.x[6] = Concat(hi_rf, want_rf)
        m.x[7] = Ptr('outputs', 0)
        m.x.update(saved_x)
        m.x[30] = Ptr('return', 0)
        m.x['sp'] = Ptr('stack', 8160)
        m.store(Ptr('stack', 8160), BitVecVal(rem, 64), 8)
        m.v = {i: list(v) for i, v in init_v.items()}

        pc, called, returned = start, False, False
        for _ in range(1000):
            op, operands = code[pc]
            _check_no_x18(op, operands, f'tail({nbytes},{out_bytes},{width}) rem={rem} pc={pc:#x}')
            rel = rels.get(pc)
            if rel is not None:
                rk, target = rel
                assert rk == 'ARM64_RELOC_BRANCH26' and op == 'bl', (nbytes, out_bytes, width, rem, pc, rel)
                _check_sp_aligned(m, f'tail({nbytes},{out_bytes},{width}) bl {target}')
                assert not isinstance(m.x[18], Ptr) and m.x[18].eq(saved_x[18])
                if target == '_memcpy':
                    dst, src, n_val = m.x[0], m.x[1], arm.concrete(m.x[2])
                    assert n_val is not None and isinstance(dst, Ptr) and isinstance(src, Ptr)
                    for j in range(n_val):
                        m.store(dst + j, m.load(src + j, 1), 1)
                    x18_b = m.x[18]
                    arm.clobber(m, keep_x0=True)
                    m.x[18] = x18_b
                    pc += 4
                    continue
                if target == '_bzero':
                    dst, n_val = m.x[0], arm.concrete(m.x[1])
                    assert n_val is not None and isinstance(dst, Ptr) and dst.region == 'stack'
                    for j in range(n_val):
                        m.store(dst + j, BitVecVal(0, 8), 1)
                    x18_b = m.x[18]
                    arm.clobber(m, keep_x0=False)
                    m.x[18] = x18_b
                    pc += 4
                    continue
                raise AssertionError((nbytes, out_bytes, width, rem, 'unexpected call in tail', target))
            if op == 'blr':
                fn = m.reg(operands[0])
                assert isinstance(fn, Ptr) and fn.region == 'fn:' + kernel_sym and fn.offset == 0 and not called
                _check_sp_aligned(m, f'tail({nbytes},{out_bytes},{width}) blr')
                assert not isinstance(m.x[18], Ptr) and m.x[18].eq(saved_x[18])
                k_in, k_grp, k_key, k_rf, k_out, k_ctr = (m.x[i] for i in range(6))
                assert isinstance(k_key, Ptr) and k_key.region == 'key' and k_key.offset == 0
                _same_bv(Extract(31, 0, k_rf), want_rf, 'tail rf')
                assert arm.concrete(k_grp) == 1
                assert isinstance(k_in, Ptr) and k_in.region == 'stack'
                assert isinstance(k_ctr, Ptr) and k_ctr.region == 'stack'
                assert isinstance(k_out, Ptr) and k_out.region == 'stack'
                _disjoint_range(k_out, width * out_bytes, k_in, width * nbytes, 'tail out/in')
                _disjoint_range(k_out, width * out_bytes, k_ctr, width * 8, 'tail out/ctr')
                want_in = in_bytes[:rem * nbytes] + [BitVecVal(0, 8)] * ((width - rem) * nbytes)
                want_ctr = ctr_bytes[:rem * 8] + [BitVecVal(0, 8)] * ((width - rem) * 8)
                _same_bytes([m.load(k_in + j, 1) for j in range(width * nbytes)], want_in, 'tail pad_in')
                _same_bytes([m.load(k_ctr + j, 1) for j in range(width * 8)], want_ctr, 'tail pad_ctr')
                for j in range(width * out_bytes):
                    m.store(k_out + j, pad_dig[j], 1)
                x18_b = m.x[18]
                arm.clobber(m, keep_x0=False)
                m.x[18] = x18_b
                called = True
                pc += 4
                continue
            _check_ret_x30(op, operands, f'tail({nbytes},{out_bytes},{width}) pc={pc:#x}')
            if re.search(r'\[\s*sp\b', ', '.join(operands)):
                _check_sp_aligned(m, f'tail({nbytes},{out_bytes},{width}) {op}')
            step_op, step_ops = op, operands
            if step_op == 'movi.2d' and len(step_ops) == 2 and step_ops[1] in ('#0', '#0x0', '#0000000000000000'):
                step_op, step_ops = 'movi', [step_ops[0] + '.2d', '#0']
            nxt = arm.step(m, pc, step_op, step_ops)
            if nxt == 'ret':
                assert isinstance(m.x[30], Ptr) and m.x[30].region == 'return' and m.x[30].offset == 0
                returned = True
                break
            pc = pc + 4 if nxt is None else nxt
        assert returned and called
        assert isinstance(m.x['sp'], Ptr) and m.x['sp'].region == 'stack' and m.x['sp'].offset == 8160
        assert set(out.bytes) == set(range(rem * out_bytes))
        _same_bytes([out.bytes[j] for j in range(rem * out_bytes)], pad_dig[:rem * out_bytes], 'tail out writeback')
        for r, v in saved_x.items():
            _same_bv(m.x[r], v, f'tail x{r}')
        for r in range(8, 16):
            for j in range(2):
                _same_bv(m.v[r][j], init_v[r][j], f'tail d{r}')


def _lia_decide(m, c):
    """LIA-accelerated drop-in for `arm.decide` during symbolic DFS over `total` and `q_*`:
    resolves linear bitvector conditions in ~1 ms instead of 5 s BV bit-blasting."""
    if isinstance(c, bool):
        return c
    c = simplify(c)
    if is_true(c):
        return True
    if is_false(c):
        return False
    if z3_holds(m.assumptions, c):
        return True
    if z3_holds(m.assumptions, Not(c)):
        return False
    raise arm.Undecided(c)


def prove_tweak_shim(code, rels, symbols, start, nbytes, out_bytes, tail_proved):
    """Exhaustive symbolic DFS over compiled `hash_packed_tweak_groups<N, OUT>` for ALL
    `total ∈ [1, 2^40]`, both AArch64 platforms (`NEON`, `SME2`), and every combination of
    SME2 accept (`SVL == 16`) vs decline (`SVL != 16`)."""
    total = BitVec('total', 64)
    flags8 = BitVec('flags', 8)
    high_flags = BitVec('high_flags', 32)
    high_plat = BitVec('high_plat', 32)
    key_bytes = [BitVec(f'key_{i}', 8) for i in range(32)]
    saved_x = {r: BitVec(f'save_x{r}', 64) for r in range(18, 30)}
    caller_x = {i: BitVec(f'caller_x{i}', 64) for i in range(18)}
    init_v = {i: [BitVec(f'v{i}_{j}', 32) for j in range(4)] for i in range(32)}
    want_rf = ZeroExt(24, flags8 | BitVecVal(11, 8)) | BitVecVal(0x100 if out_bytes == 16 else 0, 32)

    total_leaves = 0
    q_counter = [0]
    orig_decide = arm.decide
    arm.decide = _lia_decide
    try:
        for plat in (0, 1):
            stack = Region('stack', 8192, True, None, alignment=16)
            inp = Region('inputs', total * nbytes, False, lambda o: BitVec('sym_in', 8), alignment=1)
            ctr = Region('counters', total * 8, False, lambda o: BitVec('sym_ctr', 8), alignment=8)
            key = Region('key', 32, False, lambda o, kb=key_bytes: kb[o], alignment=4)
            # Mark `outputs` read-only in the shim: only proved kernels / tail helpers may write to it!
            out = Region('outputs', total * out_bytes, False, None, alignment=1)
            m0 = arm.Machine(code, {'stack': stack, 'inputs': inp, 'counters': ctr, 'key': key, 'outputs': out})
            m0.lengths.add('total')
            m0.x = dict(caller_x)
            m0.x[0] = Ptr('inputs', 0)
            m0.x[1] = Ptr('counters', 0)
            m0.x[2] = total
            m0.x[3] = Ptr('key', 0)
            m0.x[4] = Concat(high_flags, ZeroExt(24, flags8))
            m0.x[5] = Ptr('outputs', 0)
            m0.x[6] = Concat(high_plat, BitVecVal(plat, 32))
            m0.x.update(saved_x)
            m0.x[30] = Ptr('return', 0)
            m0.x['sp'] = Ptr('stack', 8192)
            m0.v = {i: list(v) for i, v in init_v.items()}

            init_conds = [UGE(total, BitVecVal(1, 64)), ULE(total, BitVecVal(MAX_GROUPS, 64))]
            worklist = [(m0, start, init_conds, BitVecVal(0, 64), 0, {})]
            leaves = 0
            while worklist:
                m, pc, conds, covered, steps, umulh_tags = worklist.pop()
                m.assumptions = list(conds)
                while True:
                    steps += 1
                    assert steps <= 2000, (nbytes, out_bytes, plat, 'step limit exceeded')
                    op, operands = code[pc]
                    _check_no_x18(op, operands, f'tweak({nbytes},{out_bytes}) p={plat} pc={pc:#x}')
                    rel = rels.get(pc)
                    if rel is not None:
                        rkind, target = rel
                        if rkind == 'ARM64_RELOC_GOT_LOAD_PAGE21':
                            assert op == 'adrp' and target in KERNEL_INFO, (nbytes, out_bytes, pc, rel)
                            m.set(operands[0], Ptr('got:' + target, 0))
                            pc += 4
                            continue
                        if rkind == 'ARM64_RELOC_GOT_LOAD_PAGEOFF12':
                            assert op == 'ldr' and target in KERNEL_INFO, (nbytes, out_bytes, pc, rel)
                            base_reg = operands[1].strip('[]').split(',')[0].strip()
                            base = m.reg(base_reg)
                            assert isinstance(base, Ptr) and base.region == 'got:' + target and base.offset == 0
                            m.set(operands[0], Ptr('fn:' + target, 0))
                            pc += 4
                            continue
                        if rkind == 'ARM64_RELOC_BRANCH26':
                            assert op in ('bl', 'b'), (nbytes, out_bytes, pc, op, rel)
                            if target in tail_proved:
                                assert op == 'bl'
                                _check_sp_aligned(m, f'tweak({nbytes},{out_bytes}) bl {target}')
                                assert not isinstance(m.x[18], Ptr) and m.x[18].eq(saved_x[18])
                                w_tail, expected_kernel = tail_proved[target]
                                fn, in_p, in_l, ctr_p, ctr_l, k_key, k_rf, out_p = (m.x[i] for i in range(8))
                                out_l = m.load(m.x['sp'], 8)
                                assert isinstance(fn, Ptr) and fn.region == 'fn:' + expected_kernel and fn.offset == 0
                                assert isinstance(k_key, Ptr) and k_key.region == 'key' and k_key.offset == 0
                                assert z3_holds(conds, Extract(31, 0, k_rf) == want_rf)
                                assert z3_holds(conds, And(in_l == out_l, ctr_l == out_l, UGE(out_l, 1), ULT(out_l, w_tail)))
                                assert isinstance(in_p, Ptr) and isinstance(ctr_p, Ptr) and isinstance(out_p, Ptr)
                                assert in_p.region == 'inputs' and ctr_p.region == 'counters' and out_p.region == 'outputs'
                                in_off, ctr_off, out_off = arm.as_bv(in_p.offset), arm.as_bv(ctr_p.offset), arm.as_bv(out_p.offset)
                                start64 = ZeroExt(3, Extract(63, 3, ctr_off))
                                assert z3_holds(conds, (ctr_off & BitVecVal(7, 64)) == 0)
                                assert z3_holds(conds, in_off == start64 * nbytes)
                                assert z3_holds(conds, out_off == start64 * out_bytes)
                                end_lane = start64 + out_l
                                assert z3_holds(conds, ULE(end_lane, total))
                                assert z3_holds(conds, ULE(start64, covered))
                                covered = If(UGT(end_lane, covered), end_lane, covered)
                                x18_b = m.x[18]
                                arm.clobber(m, keep_x0=False)
                                m.x[18] = x18_b
                                m.x[30] = Ptr('code', pc + 4)
                                umulh_tags.clear()
                                pc += 4
                                continue
                            if target in symbols:
                                _check_sp_aligned(m, f'tweak({nbytes},{out_bytes}) {op} {target}')
                                assert not isinstance(m.x[18], Ptr) and m.x[18].eq(saved_x[18])
                                if op == 'bl':
                                    m.x[30] = Ptr('code', pc + 4)
                                umulh_tags.clear()
                                pc = symbols[target]
                                continue
                            if target in KERNEL_INFO:
                                kn, kw, is_sme = KERNEL_INFO[target]
                                assert op == 'bl' and kn == nbytes
                                _check_sp_aligned(m, f'tweak({nbytes},{out_bytes}) bl {target}')
                                assert not isinstance(m.x[18], Ptr) and m.x[18].eq(saved_x[18])
                                if is_sme:
                                    assert plat == 1, 'SME2 kernel called on NEON'
                                    k_in, k_key, k_rf, k_out, k_grp, k_ctr = (m.x[i] for i in range(6))
                                else:
                                    k_in, k_grp, k_key, k_rf, k_out, k_ctr = (m.x[i] for i in range(6))
                                assert isinstance(k_key, Ptr) and k_key.region == 'key' and k_key.offset == 0
                                assert z3_holds(conds, Extract(31, 0, k_rf) == want_rf), (nbytes, out_bytes, target, 'root_flags')
                                assert z3_holds(conds, UGE(k_grp, BitVecVal(1, 64))), (nbytes, out_bytes, target, 'groups < 1')
                                assert z3_holds(conds, ULE(k_grp, BitVecVal(MAX_GROUPS // kw, 64))), (nbytes, out_bytes, target, 'groups > MAX_GROUPS // kw')
                                assert isinstance(k_in, Ptr) and isinstance(k_ctr, Ptr) and isinstance(k_out, Ptr)
                                assert k_in.region == 'inputs' and k_ctr.region == 'counters' and k_out.region == 'outputs'
                                in_off, ctr_off, out_off = arm.as_bv(k_in.offset), arm.as_bv(k_ctr.offset), arm.as_bv(k_out.offset)
                                start64 = ZeroExt(3, Extract(63, 3, ctr_off))
                                assert z3_holds(conds, (ctr_off & BitVecVal(7, 64)) == 0)
                                assert z3_holds(conds, ULE(start64, total)), (nbytes, out_bytes, target, 'start > total')
                                assert z3_holds(conds, in_off == start64 * nbytes)
                                assert z3_holds(conds, out_off == start64 * out_bytes)
                                assert z3_holds(conds, ULE(k_grp * kw, total - start64)), (nbytes, out_bytes, target, 'OOB/wrap')
                                end_lane = start64 + k_grp * kw
                                assert z3_holds(conds, ULE(start64, covered)), (nbytes, out_bytes, target, 'gap')
                                new_cov = If(UGT(end_lane, covered), end_lane, covered)
                                x18_b = m.x[18]
                                if is_sme:
                                    q_counter[0] += 1
                                    svl_dec = BitVec(f'svl_dec_{q_counter[0]}', 64)
                                    m_dec = induction.snapshot(m)
                                    arm.clobber(m_dec, keep_x0=False)
                                    m_dec.x[0] = svl_dec
                                    m_dec.x[18] = x18_b
                                    m_dec.x[30] = Ptr('code', pc + 4)
                                    m_dec.lengths.add(svl_dec.decl().name())
                                    dec_conds = list(conds) + [svl_dec != BitVecVal(16, 64)]
                                    worklist.append((m_dec, pc + 4, dec_conds, covered, steps, {}))
                                    arm.clobber(m, keep_x0=False)
                                    m.x[0] = BitVecVal(16, 64)
                                    m.x[18] = x18_b
                                    m.x[30] = Ptr('code', pc + 4)
                                    covered = new_cov
                                    umulh_tags.clear()
                                    pc += 4
                                    continue
                                arm.clobber(m, keep_x0=False)
                                m.x[18] = x18_b
                                m.x[30] = Ptr('code', pc + 4)
                                covered = new_cov
                                umulh_tags.clear()
                                pc += 4
                                continue
                            raise AssertionError((nbytes, out_bytes, plat, 'unexpected branch target', target))
                        raise AssertionError((nbytes, out_bytes, plat, 'unexpected reloc', pc, op, rel))
                    if op == 'umulh':
                        a, b = m.reg(operands[1]), m.reg(operands[2])
                        ca, cb = arm.concrete(a), arm.concrete(b)
                        nxt = arm.step(m, pc, op, operands)
                        dst_val = m.reg(operands[0])
                        dst_key = operands[0].lstrip('xw')
                        if cb is not None and not isinstance(a, Ptr):
                            umulh_tags[dst_key] = (dst_val, a, cb)
                        elif ca is not None and not isinstance(b, Ptr):
                            umulh_tags[dst_key] = (dst_val, b, ca)
                        else:
                            umulh_tags.pop(dst_key, None)
                        pc = pc + 4 if nxt is None else nxt
                        continue
                    src_key = operands[1].lstrip('xw') if len(operands) >= 2 and operands[1][:1] in ('x', 'w') else None
                    if op == 'lsr' and src_key in umulh_tags and operands[2].startswith('#'):
                        expected_expr, num, magic = umulh_tags[src_key]
                        cur_src = m.reg(operands[1])
                        if not isinstance(cur_src, Ptr) and cur_src.eq(expected_expr):
                            sh = int(operands[2].lstrip('#'), 0)
                            d = check_magic_div(magic, sh)
                            assert z3_holds(conds, ULE(num, BitVecVal(MAX_GROUPS, 64)))
                            q_counter[0] += 1
                            q = BitVec(f'q_{q_counter[0]}', 64)
                            m.lengths.add(q.decl().name())
                            conds = conds + [ULE(q * d, num), ULT(num, q * d + d), ULE(q, BitVecVal(MAX_GROUPS // d, 64))]
                            m.assumptions = list(conds)
                            umulh_tags.pop(operands[0].lstrip('xw'), None)
                            m.set(operands[0], q)
                            pc += 4
                            continue
                    # Invalidate any umulh tag whose register (xN/wN, ldp 2nd dest, or writeback base) is overwritten.
                    if operands and op not in ('cmp', 'ccmp', 'tst', 'str', 'strb', 'strh', 'stp', 'cbz', 'cbnz', 'tbz', 'tbnz'):
                        umulh_tags.pop(operands[0].lstrip('xw'), None)
                        if op == 'ldp' and len(operands) >= 2:
                            umulh_tags.pop(operands[1].lstrip('xw'), None)
                    for tok in operands:
                        if '!' in tok:
                            base_t = tok.strip('[]!').split(',')[0].strip()
                            umulh_tags.pop(base_t.lstrip('xw'), None)
                    _check_ret_x30(op, operands, f'tweak({nbytes},{out_bytes}) pc={pc:#x}')
                    if re.search(r'\[\s*sp\b', ', '.join(operands)):
                        _check_sp_aligned(m, f'tweak({nbytes},{out_bytes}) {op} at {pc:#x}')
                    step_op, step_ops = op, operands
                    if step_op == 'movi.2d' and len(step_ops) == 2 and step_ops[1] in ('#0', '#0x0', '#0000000000000000'):
                        step_op, step_ops = 'movi', [step_ops[0] + '.2d', '#0']
                    try:
                        nxt = arm.step(m, pc, step_op, step_ops)
                    except arm.Undecided as u:
                        c_expr = u.cond
                        m_false = induction.snapshot(m)
                        worklist.append((m_false, pc, conds + [Not(c_expr)], covered, steps - 1, dict(umulh_tags)))
                        conds = conds + [c_expr]
                        m.assumptions = list(conds)
                        continue
                    if nxt == 'ret':
                        to = m.x[30]
                        if isinstance(to, Ptr) and to.region == 'code':
                            pc = to.offset
                            continue
                        assert isinstance(to, Ptr) and to.region == 'return' and to.offset == 0
                        assert isinstance(m.x['sp'], Ptr) and m.x['sp'].region == 'stack' and m.x['sp'].offset == 8192
                        for r, v in saved_x.items():
                            _same_bv(m.x[r], v, f'tweak({nbytes},{out_bytes}) callee x{r}')
                        for r in range(8, 16):
                            for j in range(2):
                                _same_bv(m.v[r][j], init_v[r][j], f'tweak({nbytes},{out_bytes}) callee d{r}')
                        ret_done = m.x[0]
                        assert not isinstance(ret_done, Ptr)
                        assert z3_holds(conds, ULE(ret_done, total)), (nbytes, out_bytes, plat, 'ret_done > total')
                        assert z3_holds(conds, ULE(ret_done, covered)), (nbytes, out_bytes, plat, 'ret_done > covered')
                        assert not m.regions['outputs'].bytes, (nbytes, out_bytes, plat, 'direct write to outputs')
                        leaves += 1
                        break
                    pc = pc + 4 if nxt is None else nxt
            total_leaves += leaves
    finally:
        arm.decide = orig_decide
    return total_leaves


def _check_one_tweak_spec(item):
    nbytes, out_bytes, code, rels, loaded, tail_items = item
    tail_proved = {}
    for sym, (st, fc, fr, w_tail, k_sym) in tail_items.items():
        prove_tweak_tail_fn(fc, fr, st, nbytes, out_bytes, w_tail, k_sym)
        tail_proved[sym] = (w_tail, k_sym)
    leaves = prove_tweak_shim(code, rels, loaded, loaded[f'_probe_tweak_groups_{nbytes}_{out_bytes}'],
                              nbytes, out_bytes, tail_proved)
    return (nbytes, out_bytes), leaves


def check_tweak_shims(shim, jobs=1):
    """Prove all 6 `(N, OUT) ∈ {16,32,64} × {16,32}` specializations of
    `hash_packed_tweak_groups` and all 12 `packed_tweak_tail` helpers."""
    items = []
    for nn in (16, 32, 64):
        for oo in (16, 32):
            code, rels, loaded, tail_items = {}, {}, {}, {}
            queue = [f'_probe_tweak_groups_{nn}_{oo}']
            while queue:
                sym = queue.pop(0)
                if sym in loaded or sym in tail_items:
                    continue
                st, fc, fr = shim._load_func(sym)
                if 'packed_tweak_tail' in sym:
                    w_tail = 4 if 'Kj4_' in sym else 11
                    k_sym = f'_blake3_servil_neon_{"x4" if w_tail == 4 else "p11"}_packed_tweak{nn}'
                    tail_items[sym] = (st, fc, fr, w_tail, k_sym)
                    continue
                loaded[sym] = st
                code.update(fc)
                rels.update(fr)
                for _, (kind, dest) in fr.items():
                    if (kind == 'ARM64_RELOC_BRANCH26' and dest in shim.text_symbols
                            and dest not in KERNEL_INFO and dest not in loaded and dest not in tail_items):
                        queue.append(dest)
            items.append((nn, oo, code, rels, loaded, tail_items))
    if jobs > 1:
        res = list(workers.each(_check_one_tweak_spec, items, min(jobs, len(items))))
    else:
        res = [_check_one_tweak_spec(it) for it in items]
    assert len(res) == 6
    return res
