# independent verification of small tables. My own cutoffs, spectra (from graphs), enumeration (enum.cpp), exact dets (sympy-free Bareiss)
import subprocess, sys, json
from fractions import Fraction as F
from math import isqrt
from concurrent.futures import ThreadPoolExecutor
def det(A):
    A=[r[:] for r in A];n=len(A);p=1;s=1
    for i in range(n-1):
        if A[i][i]==0:
            for k in range(i+1,n):
                if A[k][i]: A[i],A[k]=A[k],A[i];s=-s;break
            else:return 0
        for j in range(i+1,n):
            for k in range(i+1,n):A[j][k]=(A[i][i]*A[j][k]-A[i][k]*A[j][i])//p
        p=A[i][i]
    return s*A[-1][-1]
def ch(A,z): return det([[ (z if i==j else 0)-A[i][j] for j in range(len(A))] for i in range(len(A))])
def G(v,edges):
    A=[[0]*v for _ in range(v)]
    for i,j in edges:A[i][j]=A[j][i]=1
    return A
from itertools import combinations as C
def match(v):return G(v,[(2*i,2*i+1) for i in range(v//2)])
def comp(A):return [[int(i!=j)-A[i][j] for j in range(len(A))] for i in range(len(A))]
def bmatch(v,d): # circulant bipartite degree d
    h=v//2;return G(v,[(i,h+(i+s)%h) for i in range(h) for s in range(d)])
def empty(v):return G(v,[])
K=lambda v:comp(empty(v))
cyc6=G(6,[(i,(i+1)%6) for i in range(6)])
# polynomial values P(n,r,t) at t large via the paper's Theorems 1.2-1.5, then interpolate exactly
def formula(n,r,t):
    p=(n+1)//4
    if r%4==1:
        d=(r-1)//4; g={(2,0):empty(4),(2,1):match(4),(3,0):empty(6),(3,1):match(6),(3,2):cyc6}[p,d]
        return F(4*(t+1)*ch(g,p*t+d)**2,t*t)
    if r%4==2:
        d=(r-2)//4; g={(2,0):bmatch(4,2),(2,1):K(4),(3,0):bmatch(6,3),(3,1):comp(match(6)),(3,2):K(6)}[p,d]
        return F(4*t*ch(g,p*t+d)**2,(t-1)**2)
    if r%4==3:
        d=(r+1)//4
        if 2*d>=p:
            g={(2,1):comp(match(8)) if 3*p+d-1==6 else None,(3,2):comp(match(12))}[p,d]
            return F(4*ch(g,p*t+d-1),t-3)
        return F(4*(p*(t-1)+2*d)*ch(bmatch(4*p,d),p*t+d),t*(p*t+2*d))
    d=r//4
    if 2*d<=p: return F(4*ch(empty(4*p) if d==0 else match(4*p),p*t+d),t)
    g=bmatch(4*p,p+d)
    return F(4*(p*t+2*d)*ch(g,p*t+d),(t-1)*(p*(t+1)+2*d))
def interp(xs,ys,x):
    s=F(0)
    for i in range(len(xs)):
        q=F(ys[i])
        for j in range(len(xs)):
            if j!=i:q*=F(x-xs[j],xs[i]-xs[j])
        s+=q
    return s
from functools import cache
@cache
def P(n,r,t):
    xs=list(range(10,10+n+1));v=interp(xs,[formula(n,r,x) for x in xs],t)
    assert v.denominator==1;return int(v)
def newton(v):
    while v:
        if v[0]<0:return False
        v=[v[i+1]-v[i] for i in range(len(v)-1)]
    return True
def bound(N,r,a,M,t):  # upper bound on det X^TX given M (exact rational majorant)
    n=N-1; L=F(N*r)-F(4*a,N); x=N*t+L/n
    if M is None:y=F(0)
    else:
        q=max(F(0),(F(M,N)+F(16*a*a,N*N)-L*L/n)/(n*(n-1)));sc=10**7
        y=F(isqrt(int(q*sc*sc)),sc)
    if y>x:return F(0)
    return F(N,4**n)*(x+(n-1)*y)*(x-y)**(n-1)
def ok(N,r,a,M,t,tail):
    n=N-1
    if tail:return newton([P(n,r,j)-bound(N,r,a,M,j) for j in range(t,t+n+1)])
    return P(n,r,t)>=bound(N,r,a,M,t)
def caps(N,r,t,tail):
    out=[];a=0
    while not ok(N,r,a,None,t,tail):
        lo,hi=0,200000   # least M+1 allowed: find minimal cut c with ok(c+1)
        if ok(N,r,a,0,t,tail):out.append(-1);a+=1;continue
        hi=1
        while not ok(N,r,a,hi,t,tail):
            lo=hi;hi=hi*5//4+1
            assert hi<10**6
        while hi-lo>1:
            m=(lo+hi)//2
            if ok(N,r,a,m,t,tail):hi=m
            else:lo=m
        out.append(lo);a+=1
    return out
def Sdet(S,N,t):
    B=[[N*t*(1+(i==j))+S[i][j]-S[i][0]-S[0][j]+S[0][0] for j in range(1,N)] for i in range(1,N)]
    d=det(B);assert d%4**(N-1)==0;return d//4**(N-1)
def gcap(N,r,a,u,M,t):
    # ||K1||^2 <= lam_max(K) 1'K1 ; float with generous slack
    n=N-1;L=N*r-4*a/N;V=M/N+16*a*a/N/N-L*L/n
    if V<-1e-6:return -1
    lam=N*t+L/n+(max(V,0)*(n-1)/n)**.5
    return int(4*a*(lam+4*a/N)+1)
def run(N,r,t,tail):
    c=caps(N,r,t,tail);jobs=[(N,r,a,u,M) for a,M in enumerate(c) if M>=0 for u in range(a%2,N//2+1,2)]
    def f(j):
        q=subprocess.run(['./enum2']+list(map(str,j))+[str(gcap(*j,t))],capture_output=True,text=True);assert q.returncode==0
        return j,q.stdout.split('\n')[:-1]
    bad=[];cnt=0
    with ThreadPoolExecutor(6) as ex:
        for j,L in ex.map(f,jobs):
            for l in L:
                v=list(map(int,l.split()));S=[v[i*N:i*N+N] for i in range(N)];cnt+=1
                if tail:
                    if not newton([P(N-1,r,k)-Sdet(S,N,k) for k in range(t,t+N)]):
                        ex_=[k for k in range(t,t+60) if Sdet(S,N,k)>P(N-1,r,k)]
                        bad.append((j,ex_,newton([P(N-1,r,k)-Sdet(S,N,k) for k in range(max(ex_+[t-1])+1,max(ex_+[t-1])+1+N)]),S))
                elif Sdet(S,N,t)>P(N-1,r,t):bad.append((j,[t],True,S))
    print(N-1,'r',r,'t',t,'tail' if tail else 'single','caps',c,'count',cnt,'bad',len(bad),flush=True)
    return bad
if __name__=='__main__':
    for n in (7,11):
        for t in (1,2,3): print(n,t,[P(n,r,t) for r in range(n)])
    for r in range(7):
        assert all(P(7,r,t)==1024*(t+1)**r*t**(7-r) for t in range(1,20))
    for r,t in ((1,2),(2,2),(7,2),(10,2),(6,2),(1,1),(10,1),(6,1)):
        for b in run(12,r,t,False): print('BAD',r,t,b[0],b[3])
