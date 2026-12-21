"""Run from the work directory. Alter only files in a disposable subdirectory."""
import subprocess
import sys
from tempfile import TemporaryDirectory
from pathlib import Path

def corrupt(checker,filename,i,j,expected,change):
    with TemporaryDirectory(dir='.') as tmp:
        root = Path(tmp)
        for f in Path('cert').glob('*.txt'):
            if f.name!=filename:
                (root/f.name).symlink_to(Path('..')/f)
        lines = (Path('cert')/filename).read_text().splitlines()
        fields = lines[i].split()
        fields[j] = str(change(int(fields[j])))
        lines[i] = ' '.join(fields)
        (root/filename).write_text('\n'.join(lines)+'\n')
        p = subprocess.run([sys.executable,checker,str(root)],capture_output=True,text=True)
        if p.returncode!=1 or not p.stderr.rstrip().endswith('ValueError: '+expected):
            raise RuntimeError((filename,p.stdout,p.stderr))
        print('Rejected',filename,expected,flush=True)

corrupt('check_free.py','free.txt',4,3,'wrong f(4,5)',lambda x:x-36)
corrupt('check_free.py','free.txt',4,4,'wrong f(5,5)',lambda x:x+1)
corrupt('check_entropy.py','bounds.txt',3,0,'invalid endpoint inequalities',lambda x:x+1)
corrupt('check_entropy.py','w22-0.txt',4,0,'width-22 quotient mismatch',lambda x:x//2)
corrupt('check_entropy.py','w24-3.txt',-1,0,'width-24 quotient mismatch',lambda x:x*2)
