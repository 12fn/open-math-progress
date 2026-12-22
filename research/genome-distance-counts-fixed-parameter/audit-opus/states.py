"""How many states must an online (one pass, fixed order) scorer keep? b~b' iff s(b+c)-s(b)=s(b'+c)-s(b') for all c.
Counts distinct signatures over a finite window of c: a lower bound. Residues 2..q-1 only."""
import itertools
def tab(q,K):
    d=q-2; g=[]
    for v in itertools.product(range(q),repeat=d):
        if 0<sum(v)<q and (sum((i+2)*x for i,x in enumerate(v))-1)%q==0: g.append(v)
    g=[v for v in g if not any(u!=v and all(a<=b for a,b in zip(u,v)) for u in g)]
    s={}
    for b in itertools.product(range(K+1),repeat=d):
        best=0
        for i in range(d):
            if b[i]: best=max(best,s[b[:i]+(b[i]-1,)+b[i+1:]])
        for v in g:
            if all(x>=y for x,y in zip(b,v)): best=max(best,1+s[tuple(x-y for x,y in zip(b,v))])
        s[b]=best
    return s
for q,W,Ns in ((4,40,(5,10,20,40)),(5,16,(2,4,8,12)),(6,9,(1,2,3,4))):
    d=q-2; s=tab(q,W+max(Ns)); C=list(itertools.product(range(W+1),repeat=d))
    for N in Ns:
        sig={bytes(s[tuple(x+y for x,y in zip(b,c))]-s[b] for c in C) for b in itertools.product(range(N+1),repeat=d)}
        print('q',q,'N',N,'inventories',(N+1)**d,'distinct states >=',len(sig),flush=True)
