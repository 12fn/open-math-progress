"""Black-box acceptance and rejection tests. No certificate files are edited."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

def run(name, path, error=None):
    r = subprocess.run([sys.executable,name,path],capture_output=True,text=True)
    if error is None:
        if r.returncode or 'PASS' not in r.stdout:
            raise RuntimeError(r.stderr or r.stdout)
        print(r.stdout.strip())
    else:
        if r.returncode==0 or 'ValueError: '+error not in r.stderr:
            raise RuntimeError('wrong response to mutation '+error+'\n'+r.stderr)
        print(name,'rejected mutation:',error)

run('check.py','witness.json')
run('interval.py','point.txt')
with tempfile.TemporaryDirectory(dir='.') as d:
    path=Path(d)/'mutant'
    for field,i,j,error in [('inverse',0,0,'inverse defect'),('recip',0,1,'reciprocal'),
                             ('center',2,None,'reciprocal'),('center',1,None,'frame')]:
        data=json.loads(Path('witness.json').read_text())
        if j is None:
            data[field][i]+=10**34
        else:
            data[field][i][j]+=10**38
        path.write_text(json.dumps(data))
        run('check.py',path,error)
    p=Path('point.txt').read_text().split()
    if [int(x) for x in p]!=[x for i,x in enumerate(json.loads(Path('witness.json').read_text())['center']) if i!=1]:
        raise RuntimeError('point mismatch')
    p[0]=str(int(p[0])+10**34)
    path.write_text('\n'.join(p))
    run('interval.py',path,'Newton bounds')
