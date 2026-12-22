"""Referee check 4. Own exact Collatz-Wielandt enclosures of lambda_w at (1,0) and L_w at (2,0).
Uses the connectivity transfer of grids.py idea in integers; no data from base/."""
import sys
from fractions import Fraction as Q
from math import log
def canon(t):
    d={};return tuple(d.setdefault(a,len(d)) for a in t)
def build(w,x):
    """list of elementary sparse steps as python dict maps, memoised"""
    cache=[{} for _ in range(2*w)]
    def step(st):
        for k in range(2*w-1):
            o={}
            for t,c in st.items():
                r=cache[k].get(t)
                if r is None:
                    r=[]
                    if k<w:
                        j=k;r.append((t,1));u=list(t);u[j]=99;f=x-1 if t.count(t[j])==1 else 1
                        if f:r.append((canon(u),f))
                    else:
                        j=k-w
                        if t[j]!=t[j+1]: r=[(t,1),(canon([t[j] if a==t[j+1] else a for a in t]),1)]
                    cache[k][t]=r
                for u,f in r:o[u]=o.get(u,0)+f*c
            st=o
        return st
    return step
def enc(w,x,it):
    step=build(w,x);st={tuple(range(w)):10**40}
    for i in range(it):
        st=step(st);m=max(st.values());st={t:max(1,c*10**40//m) for t,c in st.items()}
    while 1:
        n=step(st)
        if n.keys()==st.keys():break
        st={t:n.get(t,0) or st[t] for t in set(n)|set(st)}
    r=[Q(n[t],c) for t,c in st.items()]
    return min(r),max(r),len(st)
x=int(sys.argv[1]);W=int(sys.argv[2]);it=int(sys.argv[3])
B=[(Q(1),Q(1))];ro=[]
for w in range(1,W+1):
    a,b,n=enc(w,x,it);B.append((a,b))
    if w==1:assert a<=x<=b
    if w>1:
        lo,hi=a/B[w-1][1],b/B[w-1][0];ro.append((lo,hi))
        print(w,n,'rate',float(a),'ratio %.15f width %.1e'%(float(lo),float(hi-lo)),flush=True)
for w in range(2,W):
    gap=log(ro[w-2][0]/ro[w-1][1]);bd=(x**(2*w-1)*(1+x)*(2 if x==2 else 1))/(x+x*x+x**3)**(2*w)
    assert gap>=bd;print('w',w,'log gap',gap,'claimed lower bound',bd,'R',float(ro[w-2][0]/ro[w-1][1]))
if x==1 and W==10:
    from grids import table
    A=lambda w,m:table(w,m,Q(1),Q(0))[-1]
    a,b,c=A(9,9),A(10,9),A(10,10);print(a,b,c)
    u=ro[-1][1]**2*b*b/(a*c);print('alpha_0 upper bound * 10^14:',u.numerator*10**14//u.denominator,u<Q(2858099204914,10**12),u.numerator*10**12>2858099204913*u.denominator)
