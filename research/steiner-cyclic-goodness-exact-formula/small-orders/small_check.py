"""Orders 7 to 33: witnesses at k=U re-verified from scratch, and U+1 excluded by exact rational weights on pair distances."""
import itertools,subprocess
from collections import Counter
from fractions import Fraction as F
from scipy.optimize import linprog
from concurrent.futures import ThreadPoolExecutor
U=lambda v:(5*v+19)//18
A=[v for v in range(7,34) if v%6 in(1,3)]
def find(v):
    for st in ([1,3,9,v] if v%3==0 else [1,5,v] if v%5==0 else [1,v]):
        if v%st: continue
        o=subprocess.run(['./small',str(v),str(U(v)),str(st),'1','12'],capture_output=True,text=True).stdout
        if o.startswith('FOUND'): return v,st,[tuple(map(int,x.split(','))) for x in o.split(':')[1].split()]
    return v,None,None
def verify(v,st,start):
    bl={frozenset((x+s)%v for x in b) for b in start for s in range(0,v,st)}
    pc=Counter(frozenset(p) for b in bl for p in itertools.combinations(sorted(b),2))
    assert all(len(b)==3 for b in bl) and len(bl)==v*(v-1)//6 and len(pc)==v*(v-1)//2 and set(pc.values())=={1}
    assert not any(b<={(s+i)%v for i in range(U(v))} for b in bl for s in range(v))
def upper(v):
    # weights w(d) with every allowed triple >=0 and total <0 exclude k=U+1 for every STS(v), by summing over blocks
    k=U(v)+1;H=(v-1)//2;d=lambda g:min(g,v-g);rows=set()
    for a in range(1,v):
        for b in range(a,v):
            c=v-a-b
            if c>=b and a+b+1>k: rows.add(tuple(sorted((d(a),d(b),d(c)))))
    M=[[-r.count(i) for i in range(1,H+1)] for r in rows]
    s=linprog([1]*H,A_ub=M,b_ub=[0]*len(M),bounds=[(-1,1)]*H,method='highs')
    for den in range(1,200):
        w=[F(round(x*den),den) for x in s.x]
        if sum(w)<0 and all(sum(w[i-1] for i in r)>=0 for r in rows): return k,sum(w),den
    return None
with ThreadPoolExecutor(4) as ex: res=list(ex.map(find,A))
for v,st,b in res:
    if b: verify(v,st,b)
    print(v,'U',U(v),'witness step',st,'upper certificate',upper(v),b if v in(25,33) else '',flush=True)
