"""The table of trapped lines in README.md (n = 4..8), run by the event simulator (exact) and compared with the printed table, cell by cell."""
import sys, os, re
if not __debug__: sys.exit('run without -O')
from fractions import Fraction as F
from math import comb
from check_model import nxt, schur
rows=[]
for n in range(4,9):
    v=[comb(n-1,i-1)*9**(n-i)*10**(i-1) for i in range(1,n+1)]; assert schur(v) and all(q>v[0]+v[-1] for q in v[1:-1])
    st=(F(0),)*(n-1)+(F(v[0],v[0]+v[-1]),); z=st; tot=F(0)
    for k in range(n-1): t,z=nxt(v,z); tot+=t
    assert z==st; q=F(n-1)/tot/sum(v); assert F(n-1,2**(n-2))<q<1
    rows.append([str(n),', '.join(map(str,v)),str(n-1),'%.4f'%float(q),str(F(n-1,2**(n-2)))]); print('| '+' | '.join(rows[-1])+' |')
text=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','README.md')).read()
part=text.split('## Trapped lines')[1].split('\n## ')[0]
printed=[[c.strip() for c in l.strip().strip('|').split('|')] for l in part.splitlines() if re.match(r'\| *\d',l)]
assert printed==rows,('the printed table differs',printed,rows)
print('the table printed in README.md agrees with these rows, all',len(rows),'of them')
