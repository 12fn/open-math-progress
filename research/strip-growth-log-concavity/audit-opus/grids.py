"""Referee check 2. Own partition transfer for T(P_w x P_m;x,y), exact rationals.
Tests: finite inequality with bound (1), all signs, q>1 lower bound, eq (12)-type finite consequences."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
from math import log
def canon(t):
    d={};return tuple(d.setdefault(a,len(d)) for a in t)
def hor(st,j,y):
    o=defaultdict(Q)
    for t,c in st.items():
        if t[j]==t[j+1]: o[t]+=y*c
        else:
            o[t]+=c;o[canon(tuple(t[j] if a==t[j+1] else a for a in t))]+=c
    return o
def ver(st,j,x,y):
    o=defaultdict(Q)
    for t,c in st.items():
        o[t]+=c                                   # edge present
        u=list(t);u[j]=99                          # edge absent
        f=(x-1) if t.count(t[j])==1 else 1
        if f: o[canon(tuple(u))]+=f*c
    return o
def table(w,M,x,y):
    st={tuple(range(w)):Q(1)}
    for j in range(w-1):st=hor(st,j,y)
    res=[]
    def fin(st): return sum(c*(x-1)**max(t) for t,c in st.items())
    res.append(fin(st))
    for _ in range(M-1):
        for j in range(w):st=ver(st,j,x,y)
        for j in range(w-1):st=hor(st,j,y)
        res.append(fin(st))
    return res
def brute(w,m,x,y):
    V=[(i,j) for i in range(w) for j in range(m)]
    E=[(a,b) for a in V for b in V if a<b and abs(a[0]-b[0])+abs(a[1]-b[1])==1]
    t=Q(0)
    for k in range(1<<len(E)):
        p={v:v for v in V};c=len(V);n=0
        def f(v):
            while p[v]!=v:v=p[v]
            return v
        for i,(a,b) in enumerate(E):
            if k>>i&1:
                a,b=f(a),f(b)
                if a==b:n+=1
                else:p[a]=b;c-=1
        t+=(x-1)**(c-1)*(y-1)**n
    return t
def acyc(w,m):
    """orientations with one prescribed source, brute force"""
    V=[(i,j) for i in range(w) for j in range(m)];ix={v:k for k,v in enumerate(V)}
    E=[(ix[a],ix[b]) for a in V for b in V if a<b and abs(a[0]-b[0])+abs(a[1]-b[1])==1];n=0
    for k in range(1<<len(E)):
        ar=[(a,b) if k>>i&1 else (b,a) for i,(a,b) in enumerate(E)]
        ind=[0]*len(V)
        for a,b in ar:ind[b]+=1
        if [v for v in range(len(V)) if not ind[v]]!=[0]:continue
        st=[0];s=0
        while st:
            u=st.pop();s+=1
            for a,b in ar:
                if a==u:
                    ind[b]-=1
                    if not ind[b]:st.append(b)
        n+=s==len(V)
    return n
if __name__=='__main__':
    for x,y in((Q(1),Q(0)),(Q(3,2),Q(1,3)),(Q(1),Q(5))):
        for w,m in((2,3),(3,3),(3,2),(1,4)):assert table(w,m,x,y)[-1]==brute(w,m,x,y)
    for w,m in((2,3),(3,3),(2,5)):assert table(w,m,Q(1),Q(0))[-1]==acyc(w,m)
    print('transfer agrees with subset sums and with orientation enumeration')
    e=Q(1,10**6)
    xs=[Q(1),1+e,Q(11,10),Q(3,2),Q(2),Q(3),Q(10),Q(100)]
    pts=[(x,y) for x in xs for y in (Q(0),e,Q(1,2),1-e,Q(1),1+e,Q(3,2),Q(2),Q(5),Q(50))]
    for x in xs[2:]:                                   # near and on q=1
        h=1+1/(x-1); pts+=[(x,h-e),(x,h),(x,h+e)]
    W=6;M=7;n=0;tight={}
    for x,y in pts:
        q=(x-1)*(y-1);A={0:None}
        for w in range(1,W+2):A[w]=table(w,M,x,y)
        for w in range(2,W+1):
            for m in range(1,M+1):
                a=A[w][m-1]**2;b=A[w-1][m-1]*A[w+1][m-1];n+=1
                if m==1 or q==1:assert a==b
                elif q>1:
                    assert a<b
                    z=y-1;eps=min(z/(q+z),1/(1+z))
                    if m==2:D=1
                    else:D=2
                    assert Q(b,a)>=(1+z*z*(q-1)/((1+z)**2*q*q)*eps**(2*(w+1)*(D+2)))**(m-1)
                else:
                    if m==2:assert (a==b) if y==0 else a>b
                    else:
                        assert a>b
                        B=x+x*x+x**3+y
                        g=(m-2)*(1-q)*x**(2*w-1)*(1+x)/B**(2*w)
                        r=Q(a,b)-1                      # log(1+r)>=r-r^2/2, compare exactly
                        lo=max(r-r*r/2,r/(1+r)); ok=lo>=g or (log(a.numerator)+log(b.denominator)-log(a.denominator)-log(b.numerator))>=float(g)
                        assert ok,(x,y,w,m)
                        tight[x,y]=min(tight.get((x,y),9e9),float(lo/g))
        if q<1:
          for s in range(2,W+1):                        # R_{a,s} decreases in a: mixed differences
            for a_ in range(2,W+1):
              if s<M:
                R=lambda a,s:(A[a+1][s]*A[a][s-1])/(A[a][s]*A[a+1][s-1])
                assert R(a_,s)<=R(a_-1,s) and R(a_,s)<=R(a_,s-1)
    print(len(pts),'points',n,'finite inequalities; smallest gap/bound ratio',min(tight.values()))
