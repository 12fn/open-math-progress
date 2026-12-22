"""Negative tests. With --lean, needs LEAN_PATH set as in verify.sh."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys

def reject(command,expected):
    p=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if not p.returncode or expected not in p.stdout:
        raise RuntimeError((command,p.returncode,p.stdout))
    print('rejected',expected)

with TemporaryDirectory(dir='.') as work:
    tmp=Path(work)
    python=[sys.executable,'-B']
    original=Path('cert/dove.txt').read_text()
    for fragment,replacement,label in [
            ('2.3416','2.4416','stationary point'),
            ('1.125','1.135','conditional time')]:
        f=tmp/'bad.txt'
        f.write_text(original.replace(fragment,replacement))
        reject(python+['checks/check_dove.py',str(f)],label)
    lines=Path('cert/coeff.txt').read_text().splitlines()
    lines[4]=lines[4][:-1]+('0' if lines[4][-1]!='0' else '1')
    f.write_text('\n'.join(lines)+'\n')
    reject(python+['checks/check_coeff.py',str(f)],'certificate mismatch for N=7')
    lines=Path('cert/coeff.txt').read_text().splitlines()
    lines[0]=lines[0].replace('3 2 ','3 3 ')
    f.write_text('\n'.join(lines)+'\n')
    reject(python+['checks/check_counts.py',str(f)],'bad count')
    if '--lean' in sys.argv:
        # Invalid layer partner in the first branch, keeping its inverse.
        src=Path('lean/Fast.lean').read_text()
        f=tmp/'Bad.lean'
        f.write_text(src.replace('(m-i,a)','(m-i,i)',1))
        reject(['lean','-j1',str(f)],'omega could not prove')
