"""Regression tests on the PD and movie constants, run from the task root."""
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

tests = [
    ('= [-1,2,1,-2]', '= [-1,1,2,-2]', 'milnorData'),
    ('⟨6,1,7,2⟩', '⟨6,2,7,1⟩', 'diagram'),
    ('[(-9,10),(-19,20),(-11,16)]', '[(-9,10),(-11,16),(-19,20)]', 'upper'),
    ('def changes : List ℕ := [1,2,3,4]', 'def changes : List ℕ := [1,2,3,7]', 'upper'),
]

def compile_file(path):
    return subprocess.run(['bash','lean/run.sh',str(path)], stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, timeout=180)

src = Path('lean/Verify.lean')
code = src.read_text()
base = compile_file(src)
if base.returncode:
    raise SystemExit(base.stdout)
print(base.stdout,end='')
with TemporaryDirectory(dir='lean') as folder:
    path = Path(folder)/'Bad.lean'
    for old,new,check in tests:
        if code.count(old)!=1:
            raise SystemExit('bad mutation target')
        data = code.replace(old,new)
        path.write_text(data)
        result = compile_file(path)
        start = data[:data.index('theorem '+check+' ')].count('\n')+1
        end = data[:data.index('by decide +kernel',data.index('theorem '+check+' '))].count('\n')+1
        if not result.returncode or not any(
                f'Bad.lean:{n}:' in line and 'error: Tactic `decide` proved that the proposition' in line
                for n in range(start,end+1) for line in result.stdout.splitlines()):
            raise SystemExit('expected a failed kernel check for '+check+'\n'+result.stdout)
        print('PASS: kernel check',check,'rejects',new)
