"""Exhaustive check of section 3 deficits over all words, up to equality pattern."""
from itertools import product
pats=set()
for w in product(range(5),repeat=5):
    m={}; pats.add(tuple(m.setdefault(x,len(m)) for x in w))
out={}
for w in pats:
    D={(w[i],w[j]) for i in range(5) for j in range(i+1,5)}
    d={x:4*w.count(x)-2*(w.count(x)>=2)-sum(1 for a,b in D if a!=b and x in(a,b)) for x in set(w)}
    assert min(d.values())>=0 and sum(d.values())==20-2*len(D)
    if max(w.count(x) for x in w)==3: t=min(out.get('triple',99),d[max(w,key=w.count)]); out['triple']=t; out['tripletot']=min(out.get('tripletot',99),sum(d.values()))
    pos=tuple(sorted(v for v in d.values() if v))
    if 0<len(pos)<=2 and sum(pos)<=8 and max(pos)<=8:
        rep=tuple(sorted(x for x in set(w) if w.count(x)>1)); print(w,d,'loops owned',rep)
print(len(pats),out)
