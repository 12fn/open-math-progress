"""Require semantic rejection of well-formed damaged inputs, with positive controls."""
from pathlib import Path
from shutil import copytree
from subprocess import run, PIPE, STDOUT
import sys
from tempfile import TemporaryDirectory


def test(directory, upper, name, patch, reason):
    cmd = ['work/check_upper'] if upper else [sys.executable, 'check_lower.py']
    p = directory / name
    good = p.read_text()
    bad = patch(good)
    if bad == good:
        sys.exit('test made no change')
    p.write_text(bad)
    r = run(cmd + [str(directory)], stdout=PIPE, stderr=STDOUT, text=True)
    p.write_text(good)
    if r.returncode != 1 or 'REJECT ' not in r.stdout or reason not in r.stdout:
        sys.exit(f'unexpected result for {name}: {r.returncode} {r.stdout}')
    print('Expected rejection:', r.stdout.splitlines()[-1], flush=True)


with TemporaryDirectory(dir='work') as tmp:
    d = Path(tmp) / 'cert'
    copytree('cert', d)
    run(['work/check_upper', str(d)], check=True)
    run([sys.executable, 'check_lower.py', str(d)], check=True)
    test(d, True, 'six.txt', lambda s: s.split('\n', 1)[1], 'certificate mismatch')
    test(d, True, 'six.txt', lambda s: s.replace(' 40\n', ' 41\n', 1), 'certificate mismatch')
    test(d, True, 'counts.txt', lambda s: s.replace('9 40 0', '9 40 1'), 'certificate mismatch')
    test(d, False, 'orders8.txt', lambda s: '87654321\n'+s.split('\n', 1)[1], 'cycle')
    test(d, False, 'orders9.txt', lambda s: s.split('\n', 1)[1], 'row count')
print('PASS mutations')
