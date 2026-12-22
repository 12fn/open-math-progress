# Written by the referee. The hosts with 31 edges and the placements in PROOF.md, Section 3.
from definition import *
M={tuple(map(int,x.split(','))) for x in '0,2 0,5 0,7 0,8 0,9 1,4 1,7 1,9 1,10 2,4 2,5 2,8 2,10 3,5 4,7 4,8 4,9 5,7 5,8 6,8 6,9 7,9 7,10 8,10'.split()}
for n in range(11,17): print(n,check(n,11,M),flush=True)
# the table
ed=lambda i,j:(min(i,j),max(i,j))
core={(i,j) for i in range(11) for j in range(i+1,11)}-M
omit=[(8,9),(5,10),(1,10),(8,9),(8,9),(4,9),(1,5),(9,10),(7,10),(7,8),(2,4)]; rot=[4,2,2,9,1,1,1,0,0,0,3]
for w in range(11):
    L=[i for i in range(12) if i not in omit[w]]; L=L[rot[w]:]+L[:rot[w]]
    used=[ed(L[a],L[b]) for a,b in PAT]; assert (w,11) in used and all(e in core for e in used if e!=(w,11)),w
L=[i for i in range(13) if i not in (2,7,9)];L=L[3:]+L[:3]
used=[ed(L[a],L[b]) for a,b in PAT]; assert (11,12) in used and all(e in core for e in used if e!=(11,12))
print('table ok')
