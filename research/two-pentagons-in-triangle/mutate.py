"""Run the standalone checker on the original and on damaged versions."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from sys import executable

def check(f):
    return run([executable,'check.py',str(f)],capture_output=True,text=True)
original=Path('certificate.txt')
if check(original).returncode:
    raise SystemExit('control failed')
s=original.read_text()
with TemporaryDirectory(dir='.') as tmp:
    p=Path(tmp)/'bad.txt'
    for old,new,reason in [
        ('A 0 L 0 8 2 3 59','A 0 L 0 8 2 3 65','failed corner'),
        ('B 1 L 0 2 0 0 100','B 1 L 0 2 4 4 100','failed corner'),
        ('A 2 L 6 7 1 2 45\n','','coverage'),
        ('W 2 4 1 0','W 2 5 1 0','contact'),
        ('16816939','16816940','decimal')]:
        if s.count(old)!=1: raise SystemExit('mutation no longer applicable')
        p.write_text(s.replace(old,new))
        r=check(p)
        if r.returncode!=1 or not r.stderr.startswith('REJECT: '+reason):
            raise SystemExit('mutation failure: '+repr((old,r)))
        print(old.strip(),'->',new or '(deleted)', 'rejected:', reason)
