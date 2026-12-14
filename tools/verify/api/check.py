"""Check both Cargo translations of the split and generic tree. See README.md.

    python3 -I -B tools/verify/api/check.py NEW_DIRECTORY

Never reads cached project Lean files or changes the source tree. This is
a source proof, not a statement about a compiled object or a linked binary.
"""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
API = Path('tools/verify/api')
SPEC = Path('c2sp/BLAKE3')
REFERENCE = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
TARGET = 'aarch64-apple-darwin'
RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
AENEAS = 'nightly-2026.12.12-b89ab1e'
ROOTS = ['tree::wide', 'tree::root_children', 'tree::hash']
LOCAL = ROOTS + ['throughput::left_len', 'tree::left_len', 'tree::children',
                 'tree::root_children_with', 'tree::hash_tree']
MODELS = {'Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from',
          'core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt', 'core.ops.range.RangeInclusive.contains'}
MODULES = ('Api/Types Api/FunsExternal Api/Funs Blake3 Theorems Checked Split Walk/Cut Walk/Chunks '
           'Walk/Codec Walk/Contract Walk/Steps Walk/Wide Walk/Children Walk/Hash Walk/Model Claims').split()
# External correctness hypotheses, not ordinary domain conditions on inputs.
CLAIMS = {'Split.left_len': [], 'Split.walk': [], 'Split.refused': []}
NATIVE = 'not run here; run prove_hybrid.py c1 c1u separately'
CLAIMS['Walk.shortcut'] = []
for name in ('wide','finish','children','root_children','hash'):
    CLAIMS['Walk.'+name] = ['Walk.Laws']
CLAIMS.update({'Walk.realized': [], 'Walk.five': []})
REQUIRED = ['actual_api.'+r.replace('::', '.') for r in LOCAL]
REQUIRED += ['actual_api.tree.children_loop.body', 'actual_api.tree.children_loop',
             'Blake3.leftCount', 'Blake3.blake3', 'Blake3.tree.go', 'Blake3.BLAKE3_COMPRESS']
LOWERINGS = Counter({'U64.sub': 1, 'U32.sub': 2, 'U64.shl': 1, 'U64.mul': 1,
                     'Usize.mul': 3, 'Usize.add': 2, 'U64.add': 1})


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inputs(root):
    files = [Path(n) for n in ('Cargo.toml', 'build.rs', 'tools/release/Cargo.lock', 'tools/require_nextest.rs',
                              'threads/Cargo.toml', 'test_vectors/Cargo.toml')]
    for folder in ('src', 'build', 'c', 'version', API):
        files += [p.relative_to(root) for p in (root/folder).rglob('*') if p.is_file() and
                  p.suffix in ('.rs', '.toml', '.S', '.lean', '.py') and 'target' not in p.relative_to(root).parts]
    files += [SPEC/'Blake3.lean', SPEC/'Theorems.lean']
    return {str(p): digest(root/p) for p in sorted(files)}


def clean_config(root):
    for k, v in os.environ.items():
        if (k.startswith(('CARGO_PROFILE_', 'CARGO_BUILD_RUST', 'CARGO_ENCODED_RUST')) or
                k.startswith('CARGO_TARGET_') and k.endswith('_RUSTFLAGS') or
                k in ('RUSTFLAGS', 'RUSTC', 'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER', 'RUSTC_BOOTSTRAP')):
            assert not v, 'unexpected compiler override: '+k
    home = Path(os.environ.get('CARGO_HOME', Path.home()/'.cargo'))
    for config in [home, *(p/'.cargo' for p in (root, *root.parents))]:
        assert not any((config/n).exists() for n in ('config', 'config.toml')), 'unexpected Cargo override'
    assert not any((root/n).exists() for n in ('rust-toolchain', 'rust-toolchain.toml'))


def compiler(trace, sysroot, work):
    # Cargo -v (not -vv): record the observed rustc invocation, not the environment.
    cmd, = [s for s in trace.splitlines() if 'Running `' in s and '--crate-name blake3_servil_core ' in s]
    driver, rustc, *args = shlex.split(cmd.split('Running `', 1)[1].removesuffix('`'))
    driver, rustc = Path(driver), Path(rustc)
    assert driver.name == 'charon-driver' and rustc.resolve() == (sysroot/'bin/rustc').resolve()
    assert 'src/lib.rs' in args and args[args.index('--target')+1] == TARGET and '--test' not in args
    lib, = (sysroot/'lib').glob('librustc_driver-*.dylib')
    for tool in (driver, rustc):
        deps = subprocess.check_output(['otool', '-L', tool], text=True, timeout=8)
        assert any(line.split()[0].endswith(lib.name) for line in deps.splitlines() if line.strip())
    ver = subprocess.check_output([driver, rustc, '-Vv'], text=True, timeout=8,
                                  env=os.environ | {'DYLD_LIBRARY_PATH': str(lib.parent)})
    assert 'commit-hash: '+RUST in ver
    return dict(driver=digest(driver), rustc=digest(rustc), library=digest(lib), version=ver,
                args=[a.replace(str(work), '$BUILD') for a in args])


def bind(raw, gen, diagnostics, profile):
    # Reject new opaque calls. Compile the translation itself, not its axiom template.
    llbc = json.loads((raw/'api.llbc').read_bytes())
    tr = json.loads((raw/'translation.json').read_bytes())
    crate = llbc['translated']
    assert not llbc['has_errors'] and tr['charon_version'] == llbc['charon_version'] == '0.1.341'
    assert tr['aeneas_version'] == AENEAS and crate['preset'] == 'Aeneas'
    assert tr['crate'] == crate['crate_name'] == 'blake3_servil_core'
    target, = crate['target_information']
    assert target['key'] == TARGET and target['value']['is_little_endian'] and target['value']['target_pointer_size'] == 8
    dev = profile == 'dev'
    assert crate['runtime_checks'] == dict(ub_checks=dev, overflow_checks=dev, contract_checks=False)
    assert all('Structured' in d['body'] for d in crate['fun_decls'] if d and d['item_meta']['is_local'])
    assert {d['lean_name'] for d in tr['functions'] if d['is_opaque']} == MODELS
    assert {d['rust_name'] for d in tr['functions'] if d['is_local']} == {'blake3_servil_core::'+r for r in LOCAL}
    assert {f.name for f in raw.glob('*.lean')} == {'Types.lean','Funs.lean','FunsExternal_Template.lean'}
    clean = re.sub(r'\x1b\[[0-9;]*m', '', diagnostics)
    assert '[Warn' not in clean and '[Error' not in clean, clean[-2000:]
    (gen/'Api').mkdir()
    for n in ('Types.lean', 'Funs.lean'):
        shutil.copyfile(raw/n, gen/'Api'/n)
    return dict(checks=crate['runtime_checks'], models=sorted(MODELS), roots=ROOTS,
                raw={p.name:digest(p) for p in raw.iterdir() if p.is_file()})


def profile_delta(checked, release):
    """Check the observed lowering, after both proofs. Names like `i3` are not an ABI."""
    seen = Counter()
    for before, after in zip(checked.splitlines(), release.splitlines(), strict=True):
        if before == after:
            continue
        m = re.fullmatch(r'((?:let \w+ ← )lift|ok) \(Std\.(U\w+)\.wrapping_(\w+) (\S+) (\S+)\)', after.strip())
        assert m, (before, after)
        prefix, ty, op, x, y = m.groups()
        symbol = {'sub': '-', 'mul': '*', 'shl': '<<<', 'add': '+'}[op]
        assign = prefix.removesuffix('lift') if prefix != 'ok' else ''
        assert before.strip() == f'{assign}{x} {symbol} {y}', (before, after)
        seen[f'{ty}.{op}'] += 1
    assert seen == LOWERINGS, f'review profile lowering changes: {seen}'


def check(work, profile):
    sys.path.insert(0, str(ROOT/API))
    from certificate import replay
    start = time.monotonic()
    print('Cargo profile:', profile, flush=True)
    work.mkdir()
    raw, gen, obj, log, tmp = [work/n for n in ('raw', 'gen', 'obj', 'log', 'tmp')]
    for d in (raw, gen, obj, log, tmp):
        d.mkdir()
    root = work/'source'
    clean_config(ROOT)
    clean_config(root)
    original = inputs(ROOT)
    # Snapshot only the workspace inputs, proof and reference. Do not build
    # inside a checkout, read its target cache, or modify its Cargo.lock.
    for n in ('src', 'build', 'c', 'version', 'threads', 'test_vectors', str(API), str(SPEC)):
        shutil.copytree(ROOT/n, root/n, symlinks=True, ignore=shutil.ignore_patterns(
            '.git', 'target', '__pycache__', '.lake', '*.olean*'))
    for n in ('Cargo.toml', 'build.rs', 'tools/release/Cargo.lock', 'tools/require_nextest.rs'):
        (root/n).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT/n, root/n)
    shutil.copyfile(root/'tools/release/Cargo.lock', root/'Cargo.lock')
    assert inputs(root) == original
    assert digest(root/SPEC/'Blake3.lean') == REFERENCE
    assert digest(root/SPEC/'Theorems.lean') == '2cd310511a0a1a608c8dabd4ff50ee28ca64d7151e52962a7c076b53e4a36b5b'
    lean = Path(os.environ['LEANBIN']).resolve()
    prelude = Path(os.environ['AEB']).resolve()
    libs = [p/'.lake/build/lib/lean' for p in (prelude, *sorted((prelude/'.lake/packages').iterdir()))]
    assert (libs[0]/'Aeneas.olean').is_file()
    env = os.environ | dict(LEAN_PATH=os.pathsep.join(map(str, [obj, *libs])), LEAN_NUM_THREADS='2',
        RUSTUP_AUTO_INSTALL='0', CARGO_NET_OFFLINE='true', CARGO_TARGET_DIR=str(work/'cargo'),
        CARGO_INCREMENTAL='0', CARGO_BUILD_JOBS='2', TMPDIR=str(tmp))
    for k in ('LEAN_SYSROOT', 'LEAN_SRC_PATH'):
        env.pop(k, None)

    def run(tag, command, cwd=root, export=None):
        report = log/(tag.replace('/', '-')+'.log')
        with report.open('xb') as f:
            out = export.open('xb') if export else f
            try:
                result = subprocess.run(['timeout', '-k', '2s', '42s', *command], cwd=cwd, env=env,
                                        stdout=out, stderr=f, timeout=46)
            finally:
                out.close()
        msg = report.read_text()
        print(f'{tag}: exit {result.returncode}', flush=True)
        if result.returncode:
            # The goal can be buried before a page of unused-simp warnings.
            excerpt = msg.split('⊢', 1)
            detail = msg[:240]+"\n⊢"+excerpt[1][:1750] if len(excerpt)==2 else msg[-2200:]
            sys.exit(f'{report}:\n{detail}')
        return msg

    assert RUST in run('rustc', ['rustc','-Vv'])
    assert LEAN in run('lean', [lean/'lean','--version'])
    assert AENEAS in run('version', ['aeneas','-version'])
    llbc = raw/'api.llbc'
    cmd = ['charon', 'cargo', '--sysroot', 'default', '--preset=aeneas', '--dest-file', llbc]
    for item in ROOTS:
        cmd += ['--start-from', 'crate::'+item]
    opts = ['--release'] if profile=='release' else []
    sysroot = Path(run('sysroot', ['rustc','--print','sysroot']).strip())
    trace = run('charon', cmd+['--', '--lib', *opts, '--locked', '--target', TARGET, '-v'])
    rust = compiler(trace, sysroot, work)
    diagnostics = run('aeneas', ['aeneas', '-backend', 'lean', '-dest', raw, '-namespace', 'actual_api',
        '-split-files', '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000', '-max-recdepth',
        '16000', '-print-error-emitters', '-filter-trait-methods', llbc])
    interface = bind(raw, gen, diagnostics, profile)
    sources = {}
    for name in MODULES:
        cwd = (root/SPEC if name in ('Blake3','Theorems') else gen if name in ('Api/Types','Api/Funs') else root/API)
        output = obj/(name+'.olean')
        output.parent.mkdir(exist_ok=True)
        sources[name] = digest(cwd/(name+'.lean'))
        msg = run(name, [lean/'lean', '-s', '192000', '-DwarningAsError=true', '-o', output, name+'.lean'], cwd)
        if name == 'Claims':
            print(msg, end='')
            assert msg.splitlines() == [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in CLAIMS]
    proof = work/'proof.ndjson'
    assert not run('export', [lean/'leanexport', 'Claims', '--', *CLAIMS], work, proof)
    terms = replay(proof, digest(proof), CLAIMS, REQUIRED)
    assert inputs(root) == original == inputs(ROOT)
    assert digest(root/'Cargo.lock') == original['tools/release/Cargo.lock']
    result = dict(profile=profile, target=TARGET, compiler=rust, extraction=interface, inputs=original,
                  assumptions=CLAIMS, native_evidence=NATIVE,
                  sources=sources, proof=terms, seconds=round(time.monotonic()-start,3))
    (work/'checked.json').write_text(json.dumps(result, sort_keys=True, indent=2)+'\n')
    print(profile, 'kernel accepted', terms['sha256'], result['seconds'], 's', flush=True)
    return result


def both(output):
    assert not output.is_relative_to(ROOT), 'use a new directory outside the repository'
    output.mkdir()
    a, b = (check(output/p,p) for p in ('dev','release'))
    assert a['inputs'] == b['inputs']
    assert all(b['sources'][n] == h for n,h in a['sources'].items() if n!='Api/Funs')
    profile_delta(*[(output/p/'raw/Funs.lean').read_text() for p in ('dev','release')])
    assert a['proof']['definitions'] == b['proof']['definitions']
    exports = {d['profile']:{k:d['proof'][k] for k in ('sha256','size')} for d in (a,b)}
    policy = dict(format=1, target=TARGET, claims=CLAIMS, definitions=a['proof']['definitions'],
                  exports=exports, axioms=a['proof']['axioms'], native_evidence=NATIVE)
    (output/'passed.json').write_text(json.dumps(policy, indent=2)+'\n')
    labels = sorted({s for assumptions in CLAIMS.values() for s in assumptions})
    print(f'Both profiles: {len(CLAIMS)} source statements checked. No binary claim.')
    print('External hypotheses:', labels, '| Native evidence:', NATIVE)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=2:
        sys.exit(__doc__)
    both(Path(sys.argv[1]).resolve())
