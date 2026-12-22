import re,ast
from collections import Counter
from verify import G
s=open('../../lean/Designs.lean').read(); c=Counter()
for n,args,T in re.findall(r'theorem (d\w+) : ∃ rows, realizes (\d+ \d+ \d+ \d+)\s+(\[\[.*?\]\]|\[.*?\]) rows = true',s,re.S):
    v,b,k,r=map(int,args.split()); T=ast.literal_eval(T); p=n[1:].split('_')
    lam,q=divmod(r*(k-1),v-1); assert r*v==b*k
    if p[0]=='bibd': assert (v,k)==(int(p[1]),int(p[2])) and q==0; D=None; c['bibd']+=1
    else: assert (v,q,k,b)==tuple(map(int,p[:4])),n; D=G[v,q][int(p[4][1:])][0]; c[v,q,k,b]+=1
    assert T==[[lam+(int(D[i,j]) if D is not None else 0) for j in range(i+1,v)] for i in range(v)],n
print('Lean targets match XML-derived targets',sum(c.values()),dict(c))
s=open('../../lean/Bound.lean').read(); c=Counter()
from itertools import combinations
for S,n,b,sl,nums in re.findall(r'-- Subset (\[.*?\]).*?\ntheorem (no_\w+) : ¬ feasible (\d+) (\d+) \(List.sum (\[.*?\])\)',s):
    v,q,k,bb,g=n[3:].split('_'); v,q,k,b,g=int(v),int(q),int(k),int(b),int(g[1:]); assert int(bb)==b; S=ast.literal_eval(S); r=b*k//v; lam=r*(k-1)//(v-1); D=G[v,q][g][0]
    assert int(sl)==r*len(S) and ast.literal_eval(nums)==[lam+int(D[i,j]) for i,j in combinations(S,2)]; c[v,q,k,b]+=1
print('obstruction instances match',sum(c.values()),dict(c))
