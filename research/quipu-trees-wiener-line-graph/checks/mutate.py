"""Black-box mutation test for both verifiers. Run from the project root."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys

def check(cmd,filename,accept):
    p = run([*cmd,str(filename)],capture_output=True,text=True)
    if accept:
        if p.returncode or ' OK ' not in p.stdout:
            raise SystemExit(f'positive control failed: {cmd}, {filename}, {p.stderr}')
    elif p.returncode!=1 or not p.stderr.startswith("REJECT"):
        raise SystemExit(f'mutant not properly rejected: {cmd}, {filename}, {p.stderr}')

def mutate(path,changes):
    rows = [list(map(int,row.split())) for row in path.read_text().splitlines()]
    for i,j,d in changes:
        rows[i][j] += d
    return ''.join(' '.join(map(str,row))+'\n' for row in rows)

with TemporaryDirectory(dir='build') as tmp:
    for command in (['build/bfs'],[sys.executable,'checks/cuts.py']):
        steps = 0
        for path in sorted(Path('certificates').glob('*.txt')):
            small = path.name.startswith('seed')
            if small:
                check(command,path,True)
            changes = [[(0,1,1)],[(0,3,1)],[(1,1,1)]]
            if small:
                changes.extend([[(0,4,1)],[(-1,-1,1)],[(-1,4,1)],[(1,1,-1),(1,2,1)]])
            if path.stem=='seed1':
                # Move the last vertex of the 21-arm onto the 1-arm.
                # N, M and maximum degree are unchanged. Adjust W(T) by
                # removing the cut of size 21 and adding the cut of size 2.
                changes.append([(1,1,-1),(1,2,1),(0,4,2*(28-2)-21*(28-21))])
            for i,ops in enumerate(changes):
                target = Path(tmp)/f'{path.stem}-mutant-{i}'
                target.write_text(mutate(path,ops))
                check(command,target,False)
                steps += 1
        if steps!=38:
            raise SystemExit('certificate inventory changed')
        print(command[-1], 'properly rejected',steps,'corruptions')
