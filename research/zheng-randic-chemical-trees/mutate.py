"""Exercise the standalone checker as a separate program on altered files."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

rows = Path('certificates/powers.txt').read_text().splitlines()
with TemporaryDirectory(dir='.') as folder:
    f = Path(folder)/'candidate.txt'

    def try_rows(lines, good=False, program='check.py'):
        f.write_text('\n'.join(lines)+'\n')
        result = run([sys.executable, program, str(f)], capture_output=True, text=True)
        if good:
            if result.returncode or not result.stdout.startswith('PASS'):
                raise RuntimeError('valid control failed: '+result.stderr)
        elif result.returncode != 1 or not result.stderr.startswith('REJECT '):
            raise RuntimeError('expected explicit rejection: '+f.read_text()+result.stderr)

    try_rows(rows, True)
    count = 0
    for i, row in enumerate(rows):
        for j in range(1,7):
            for delta in (-1,1):
                cols = row.split()
                cols[j] = str(int(cols[j])+delta)
                try_rows(rows[:i]+[' '.join(cols)]+rows[i+1:])
                count += 1
    for corrupted in (rows[:-1], rows+rows[:1], rows[::-1],
                      [rows[0].replace('0.75','0.74')]+rows[1:]):
        try_rows(corrupted)
        count += 1
    print(f'PASS. Accepted control and rejected {count} corrupted certificates.')
    tree = Path('certificates/tree117.txt').read_text().splitlines()
    try_rows(tree, True, 'check_example.py')
    path = [f'{i} {i+1}' for i in range(1,117)]
    for bad in (tree[1:],tree[:-1]+tree[:1],tree[:-1]+['1 117'],
                tree[1:]+['2 4'],path):
        try_rows(bad, False, 'check_example.py')
    print('PASS. Accepted example and rejected five replacements, including the path.')
