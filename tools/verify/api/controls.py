"""Separate, disposable source mutations. Run after the positive check."""
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
API = Path('tools/verify/api')
SPLIT = '    assert!(len > CHUNK_LEN as u64, "a chunk or less does not split");'
CASES = [
    ('split', 'throughput.rs', 'let chunks = (len - 1) / CHUNK_LEN as u64;',
     'let chunks = (len - 2) / CHUNK_LEN as u64;', 'dev', 'Split'),
    ('release', 'throughput.rs', SPLIT, '    #[cfg(debug_assertions)]\n'+SPLIT, 'release', 'Split'),
    ('advance', 'tree.rs', 'counter + (l / CHUNK_LEN) as u64, hi', 'counter + l as u64, hi', 'dev', 'Walk-Wide'),
    ('early', 'tree.rs', 'while n > 2 {', 'while n > 3 {', 'dev', 'Walk-Children'),
    ('swap', 'tree.rs', '    [cvs[0], cvs[1]]\n}', '    [cvs[1], cvs[0]]\n}', 'dev', 'Walk-Children'),
    ('shortcut', 'tree.rs', '        if input.len().is_power_of_two() {\n'
     '            assert_eq!(n, degree, "a whole subtree cut fills degree values");\n        }\n',
     '', 'dev', 'Walk-Steps'),
    ('distance', 'tree.rs', 'wide(k, a, b.len() + ahead, counter, lo)',
     'wide(k, a, ahead, counter, lo)', 'dev', 'Walk-Wide'),
]


def reject(folder, name, file, old, new, profile, module):
    folder.mkdir()
    copy = folder/'candidate'
    shutil.copytree(ROOT, copy, symlinks=True, ignore=shutil.ignore_patterns(
        '.git', '.lake', 'target', 'tmp', '__pycache__', '*.olean*'))
    path = copy/'src'/file
    text = path.read_text()
    assert text.count(old) == 1, 'update control: '+name
    path.write_text(text.replace(old, new))
    work = folder/'check'
    with (folder/'run.log').open('xb') as log:
        result = subprocess.run(['timeout', '-k', '3s', '300s', sys.executable, '-I', '-B', '-u',
                                 copy/API/'check.py', work], timeout=307, stdout=log, stderr=log)
    # A different rejection (e.g. a compiler error, missing dependency,
    # failed signature binding, timeout, or a linter) does not pass.
    assert result.returncode == 1 and not (work/'passed.json').exists(), name
    if profile == 'release':
        assert (work/'dev/checked.json').exists(), 'dev should still pass'
    stage = work/profile
    assert (stage/'obj/Api/Funs.olean').exists()
    errors = (stage/'log'/(module+'.log')).read_text()
    assert 'timeout' not in errors.lower() and 'unknown identifier' not in errors.lower(), name
    proof_error = next(s for s in errors.splitlines() if '.lean:' in s and ': error:' in s and 'unused' not in s.lower())
    assert any(s in proof_error for s in ('unsolved goals','Tactic `','Type mismatch','omega could not')), proof_error
    if name == 'release':
        assert 'unsolved goals' in proof_error and 'fail Error.assertionFailure' in errors
    print(f'{name}: rejected in {profile} at {proof_error}', flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        sys.exit('Usage: python3 -I -B controls.py NEW_DIRECTORY')
    out = Path(sys.argv[1]).resolve()
    assert not out.is_relative_to(ROOT)
    out.mkdir()
    for case in CASES:
        reject(out/case[0], *case)
