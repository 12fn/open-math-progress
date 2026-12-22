"""Black-box corruptions, including a single last-place change."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys
data=Path('switches.txt').read_text().splitlines()
def changed(i,step):
    out=data.copy()
    r,a=map(int,out[i].split())
    out[i]=f'{r} {a+step}'
    return out
with TemporaryDirectory(dir='.') as folder:
    p=Path(folder)/'copy.txt'
    for name,lines in [('original',data),('one unit up',changed(13,1)),
                       ('one unit down',changed(5,-1)),('wrong side',changed(2,10**32)),
                       ('missing',data[:-1]),('duplicate',data[1:2]+data[1:])]:
        p.write_text('\n'.join(lines)+'\n')
        res=run([sys.executable,'check.py',str(p)],capture_output=True,text=True)
        if (name=='original' and res.returncode!=0) or (name!='original' and
                (res.returncode!=1 or 'ValueError:' not in res.stderr)):
            raise SystemExit('unexpected result '+name+res.stderr)
        print(name, res.stderr.splitlines()[-1] if res.returncode else 'accepted')
    p.write_text('4 20 120 872 7536 1000\n')
    res=run([sys.executable,'check.py','switches.txt',str(p)],capture_output=True,text=True)
    if res.returncode!=1 or 'ValueError: constant coefficient' not in res.stderr:
        raise SystemExit('unexpected enclosure test result '+res.stderr)
    print('false remainder bound',res.stderr.splitlines()[-1])
