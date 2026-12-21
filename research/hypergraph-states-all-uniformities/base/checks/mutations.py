"""Check rejection of malformed certificates and incorrect leaf claims."""
from pathlib import Path
from subprocess import run
import sys

source = Path('checks/tree.txt').read_text()
tokens = source.splitlines()[0].split()
i = next(i for i,key in enumerate(tokens) if key.isdigit())
j = next(i for i,key in enumerate(tokens) if key == '-')
k = next(i for i,key in enumerate(tokens) if key.isdigit() and int(key)>0)

def change(index,value):
    changed = tokens[:]
    changed[index] = value
    return ' '.join(changed)+'\n'+source.split('\n',1)[1]

for name, candidate in [
    ('missing root',source.split('\n',1)[1]),
    ('trailing data',source+'0\n'),
    ('incorrect discard',change(i,'-')),
    ('outside witness',change(i,'7501')),
    ('insufficient witness',change(k,'0')),
    ('unjustified witness on discard',change(j,'0')),
    ('incorrect subdivision',change(0,'b')),
    ('extra first-row token',change(0,'x 0')),
]:
    proc = run([sys.executable,'-B','checks/read.py','-'],input=candidate,text=True,
               capture_output=True,timeout=30)
    if proc.returncode != 1 or proc.stderr.strip() != 'REJECT':
        raise RuntimeError((name,proc.returncode,proc.stdout,proc.stderr))
    print('REJECT as expected:',name)
