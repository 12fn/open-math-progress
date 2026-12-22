"""Negative tests. The unmodified input has to pass first."""
from pathlib import Path
from subprocess import run, PIPE

original = Path('certificate.txt').read_bytes()
def replay(data):
    return run(['./check'],input=data,stdout=PIPE,stderr=PIPE)

def reject(case, data, why):
    p = replay(data)
    if p.returncode != 1 or not p.stderr.startswith(b'REJECT '+why):
        raise SystemExit((case, p.returncode, p.stdout, p.stderr))
    print(case, p.stderr.decode().strip())

good = replay(original)
if good.returncode or b'PASS' not in good.stdout:
    raise SystemExit((good.stdout, good.stderr))
print(good.stdout.decode().strip())
head, tree, rest = original.split(b'\n', 2)
for idx, name, reason in [(0,'omit endpoint',b'coverage'), (2,'underpay positive angles',b'corona'),
                          (5,'underestimate shrink',b'221 geometry'),(7,'remove gap budget',b'transport')]:
    fields = head.split()
    fields[idx] = b'4533' if idx==0 else b'1'
    reject(name,b' '.join(fields)+b'\n'+tree+b'\n'+rest,reason)
for c, name, reason in [(b'x','claim impossible root',b'unproved exclusion'),
                        (b'd','claim derivative on full cube',b'edge on derivative box'),
                        (b'v','force value at equality',b'value')]:
    altered=tree.replace(b'd',b'v',1) if c==b'v' else c
    reject(name, head+b'\n'+altered+b'\n'+rest,reason)
reject('truncate tree',head+b'\n'+tree[:-1]+b'\n'+rest,b'missing node')
probe=Path('outer.txt').read_bytes()
for data,expected in [(probe,0),(probe.replace(b'28636',b'28640').replace(b'28635',b'28639'),1)]:
    p=run(['./check','--outer'],input=data)
    if p.returncode!=expected:
        raise SystemExit('unexpected outer diagnostic result')
print('outer mutation rejected')
