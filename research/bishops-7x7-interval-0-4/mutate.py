"""Run the standalone auditor on a control and three damaged certificates."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

original = Path('census.txt').read_text(encoding='ascii').splitlines()
subprocess.run(['./verify', 'census.txt'], check=True)

def test(name, lines, reason):
    with TemporaryDirectory(dir='.') as d:
        path = Path(d) / 'corrupt.txt'
        path.write_text('\n'.join(lines) + '\n', encoding='ascii')
        p = subprocess.run(['./verify', str(path)], capture_output=True, text=True)
        if p.returncode != 1 or not p.stderr.startswith('rejected: ' + reason):
            raise RuntimeError((name, p.returncode, p.stdout, p.stderr))
        print(name, p.stderr.strip())

changed = original.copy()
for i,delta in [(1,1),(2,-1)]:
    head, count = changed[i].rsplit(' ', 1)
    changed[i] = f'{head} {int(count)+delta}'
test('redistribute even multiplicities', changed, 'census mismatch')
changed = original.copy()
del changed[-8]
test('omit last odd profile', changed, 'census mismatch')
changed = original.copy()
changed[-7] = changed[-7][1] + changed[-7][0] + changed[-7][2:]
test('move a bishop', changed, 'unbalanced witness')
