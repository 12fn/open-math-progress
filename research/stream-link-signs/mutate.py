"""Run the standalone verifier as a process on the original and altered documents."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

base = Path(__file__).resolve().parent
def run(path):
    return subprocess.run([sys.executable, str(base/'verify.py'), str(path)],
                          capture_output=True, text=True)

if __name__=='__main__':
    original = base/'certificate.json'
    if run(original).returncode:
        sys.exit('Original rejected')
    with TemporaryDirectory(dir=base) as folder:
        bad = Path(folder)/'bad.json'
        for key,indices,value in [
                ('barriers',[0,0,0],-2110),('barriers',[1,1,2],1835),
                ('merged',[0,0],870),('merged',[1,2],1201),
                ('L',[3,0],3),('u',[2],'1092/1000'),('r',[1],'9'),
                ('adjoint',[0],'1/2'),('directed',[],'-1/20'),
                ('symmetric',[],'1/250'),('growth',[3],2),
                ('polynomials',[0,1],9),('polynomials',[1,4],23),
                ('intervals',[0,3,0],'282932/100000'),('intervals',[1,3,1],'286598/100000')]:
            c = json.loads(original.read_text())
            obj = c
            for i in [key]+indices:
                parent,obj = obj,obj[i]
            parent[i] = value
            bad.write_text(json.dumps(c))
            p = run(bad)
            if p.returncode!=1 or not p.stderr.startswith('REJECT '):
                sys.exit(f'unexpected response {p}')
            print(key,indices,p.stderr.strip())
