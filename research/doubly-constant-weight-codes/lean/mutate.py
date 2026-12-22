"""A wrong certificate must fail specifically at kernel evaluation."""
import subprocess
from pathlib import Path
from write import write
import re
name='Damaged'
p=Path(name+'.lean')
try:
    write(23,[23],name)
    s=p.read_text()
    # Replace the second packed support with the first, leaving the count alone.
    i=s.index('private def d23_23')
    m=re.search(r'\((\d+),(\d+)\)',s[i:])
    n=int(m[2])
    mask=(1<<34)-1
    z=(n&~(mask<<34))|((n&mask)<<34)
    if z==n: raise RuntimeError('mutation had no effect')
    p.write_text(s[:i+m.start(2)]+str(z)+s[i+m.end(2):])
    r=subprocess.run(['./run',str(p)],capture_output=True,text=True)
    msg=r.stdout+r.stderr
    if not r.returncode or 'decide' not in msg or 'mask' not in msg:
        raise RuntimeError(msg[:600])
    print('Lean rejected duplicate base word in (23,23).')
finally:
    p.unlink(missing_ok=True)
