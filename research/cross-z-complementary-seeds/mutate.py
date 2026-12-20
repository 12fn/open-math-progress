"""Negative controls. Run after compiling check.cpp and the Lean files."""
from pathlib import Path
import subprocess as sp
import tempfile

req='60 66 70 72 76 84 88 92'.split()
spectrum=['6',*map(str,range(8,165,4))]
t=Path('cert/targets.txt').read_bytes()
s=Path('cert/spectrum.txt').read_bytes()

def change(data,old,new):
    if old not in data:
        raise ValueError(f'missing marker {old!r}')
    return data.replace(old,new,1)

def check(label,src,ms,where):
    with tempfile.TemporaryDirectory(dir='tmp') as d:
        path=Path(d)/'mutant'
        path.write_bytes(src)
        p=sp.run(['tmp/check',str(path),*ms],capture_output=True)
        if p.returncode!=1 or not p.stderr.startswith(b'REJECT '+where):
            raise RuntimeError((label,p))
    print('Rejected',label)

# Each mutation must reach its intended check. Parsing errors and crashes do not count.
check('wrong node count',change(t,b'940494',b'940495'),req,b'at M=92')
check('invented solution',change(t,b'solutions 0',b'solutions 1'),req,b'at M=60')
check('missing endpoint branch',t.replace(t.splitlines(True)[5],b'',1),req,b'at M=66')
check('truncation',t[:-1],req,b'at M=92')
check('extra bytes',t+b'x',req,b'trailing')
check('flipped witness sign',change(s,b'++ ++-+',b'++ ++++'),spectrum,b'at M=6')

def kernel(label,filename,old,new,marker):
    src=change(Path('lean',filename).read_text(),old,new)
    p=sp.run(['lean/run.sh','--stdin'],input=src,text=True,capture_output=True)
    log=p.stdout+p.stderr
    if p.returncode!=1 or 'Tactic `decide` proved' not in log or 'is false' not in log or marker not in log:
        raise RuntimeError((label,log[:1200]))
    print('Kernel rejected',label)

kernel('wrong equation index','M60.lean','([], [0]),','([], [1]),','fits (2 * 30 + 1)')
kernel('wrong witness','Spectrum.lean','2 8 (by decide +kernel)','2 0 (by decide +kernel)','checkWitness 3 2 0')
