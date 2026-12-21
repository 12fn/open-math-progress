"""Black-box negative tests of the stand-alone checker."""
import json, subprocess, sys, tempfile
from pathlib import Path
base=Path(__file__).resolve().parent
def invoke(p):
    return subprocess.run([sys.executable,str(base/'check.py'),str(p)],
                          capture_output=True,text=True)
p=base/'certificate.json'
if invoke(p).returncode!=0:
    sys.exit('positive control failed')
with tempfile.TemporaryDirectory(dir=base) as d:
    f=Path(d)/'bad.json'
    for key in ['P','S','l','h','den','cuts','disc0','disc1','strip']:
        obj=json.loads(p.read_text())
        if key=='den':
            obj[key]+=1
        elif key=='cuts':
            obj[key][1]='5/2'  # ordered but misses first root
        elif key=='strip':
            obj[key][2]='3'
        else:
            obj[key][2]+=1
        f.write_text(json.dumps(obj))
        r=invoke(f)
        if r.returncode!=1 or not r.stderr.startswith('REJECT:'):
            sys.exit('unexpected outcome for '+key+' '+r.stdout+r.stderr)
        print(key,r.stderr.strip())
with tempfile.TemporaryDirectory(dir=base) as d:
    src=base/'slices.json'
    dest=Path(d)/'bad.json'
    run=[sys.executable,str(base/'check_slices.py')]
    subprocess.run(run+[str(src)],check=True)
    obj=json.loads(src.read_text())
    obj[15][3]-=1
    dest.write_text(json.dumps(obj))
    r=subprocess.run(run+[str(dest)],capture_output=True,text=True)
    if r.returncode!=1 or not r.stderr.startswith('REJECT: slice mismatch'):
        sys.exit('unexpected outcome for slice mutation '+r.stdout+r.stderr)
    print('slices',r.stderr.strip())
