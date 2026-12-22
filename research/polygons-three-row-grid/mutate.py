"""Check acceptance first, then require a specific rejection for each change."""
import subprocess
import sys
import tempfile
from pathlib import Path

def test(folder, error=''):
    p = subprocess.run([sys.executable,'check.py',str(folder)],text=True,capture_output=True)
    if not error:
        if p.returncode:
            raise RuntimeError(p.stderr)
        print(p.stdout.strip())
    elif p.returncode != 1 or p.stderr.strip() != 'REJECT: '+error:
        raise RuntimeError((error,p.stdout,p.stderr))
    else:
        print('rejected as expected:',error)

with tempfile.TemporaryDirectory(dir='.') as tmp:
    root = Path(tmp)
    files = ['terms.txt','bounds.txt','oeis.txt']
    for name in files:
        (root/name).write_bytes(Path(name).read_bytes())
    test(root)
    def damage(name,old,new,reason):
        p = root/name
        original = p.read_text()
        if old not in original:
            raise RuntimeError(old)
        p.write_text(original.replace(old,new,1))
        test(root,reason)
        p.write_text(original)
    damage('terms.txt','4 62 ','4 63 ','count at 4')
    damage('terms.txt','5000 ','5000 1','count at 5000')
    damage('terms.txt','66.2524925890','66.2524925891','rounding at 500')
    damage('oeis.txt','11 434602280','11 434602279','OEIS at 11')
    damage('bounds.txt','66.27113294 66.27113295','66.27113293 66.27113294','bad constant enclosure')
