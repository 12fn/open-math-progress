"""Negative controls. Run exactly the standalone CLI against changed data."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys

def reject(program,contents,why):
    with TemporaryDirectory(dir='.') as d:
        p = Path(d)/'bad.txt'
        p.write_text(contents)
        result = run([sys.executable,program,str(p)],capture_output=True,text=True)
        if result.returncode==0 or ('ValueError: '+why) not in result.stderr:
            raise RuntimeError(f'failed negative control {program} {why}: {result}')
        print('rejected',program,why)

a = Path('eight.txt').read_text()
reject('check8.py',a.replace('a p','a -p',1),'Pluecker')
reject('check8.py',a.replace(a.splitlines()[0],a.splitlines()[1]),'Gram')
b = Path('twelve.txt').read_text().splitlines()
def damage(i,j,delta,reason):
    lines = b.copy()
    row = lines[i].split()
    row[j] = str(int(row[j])+delta)
    lines[i] = ' '.join(row)
    reject('check12.py','\n'.join(lines),reason)
damage(20,0,10**12,'residual')
damage(20,3,10**8,'linear part')
damage(1,0,-int(b[1].split()[0]),'sign/pivot')
d = Path('intervals.txt').read_text()
reject('angles.py',d.replace('1.3448','1.3447'),'angle')
