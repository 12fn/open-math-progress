"""Rows of the equations in charges.py at N=3, by listing all labelled parents.
Standard library only. Takes some minutes. States with more than six gametes
cannot occur at N=3 and are left out."""
from charges import *
import itertools
def M(s,N):
    D=2*N; n=len(s); o=defaultdict(int); tot=0; L=len(s[0])
    opts=[]
    for g in s:
        a=[]
        for c in range(N):
            for w in product((0,1),repeat=L): a.append(tuple((2*c+w[l],l,g[l]) for l in range(L) if g[l]))
        opts.append(a)
    for ch in product(*opts):
        acc={}
        for c in ch:
            for lab,l,x in c: acc[lab,l]=acc.get((lab,l),0)+x
        o[tuple(sorted(acc.items()))]+=1; tot+=1
    return o,tot
def U(s,N):
    D=2*N; L=len(s[0]); opts=[]
    for g in s:
        a=defaultdict(int)
        for i in range(D):
            for j in range(D):
                for w in product((i,j),repeat=L): a[tuple((w[l],l,g[l]) for l in range(L) if g[l])]+=1
        opts.append(list(a.items()))
    o=defaultdict(int); tot=0
    for ch in product(*opts):
        acc={}; m=1
        for c,k in ch:
            m*=k
            for lab,l,x in c: acc[lab,l]=acc.get((lab,l),0)+x
        o[tuple(sorted(acc.items()))]+=m; tot+=m
    return o,tot
def conv(o,tot,L):
    r=defaultdict(int)
    for k,v in o.items():
        g={}
        for (lab,l),x in k: g.setdefault(lab,[0]*L)[l]=x
        r[canon(tuple(sorted(map(tuple,g.values()))))]+=v
    return {k:Fr(v,tot) for k,v in r.items()}
for L,p in ((2,2),(3,1)):
    for sch,f in (('M',M),('U',U)):
        T=closure(L,p,sch); n=0
        for s in T:
            if len(s)>6: continue
            assert conv(*f(s,3),L)==rowval(T,s,sch,3),(sch,s); n+=1
        print('N=3 L',L,'p',p,sch,n,'rows of',len(T),'match a literal listing',flush=True)
