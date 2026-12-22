import random
from own import *
from fractions import Fraction as F
random.seed(7)
import mpmath as mp
# thesis full systems, implemented from the thesis' own recursions (s_m top weight, unit starting rows)
def full(X,Y,m,N,start=0):
    s,x,y,S,Xb=seas(X,Y,N); d=4-m
    V=[[F(int(i==j)) for j in range(d)] for i in range(d)]  # rows phi(0..d-1)
    for r in range(d,N+d+1):
        row=[]
        for j in range(d):
            t=V[r-d][j]-sum(g(s,r+m-k)*V[k][j] for k in range(1,r))
            t+=(x(r+m-1)*y(0)+x(r+m-2)*y(1))*V[1][j]
            if r!=2: t+=x(r+m-2)*y(0)*V[2][j]
            row.append(t/s[m])
        V.append(row)
    return V
bad={}
def chk(k,ok): r=bad.setdefault(k,[0,0]); r[0]+=1; r[1]+=not ok
N=24
def rl(minv): return law(random.choice([minv+1,minv+2,5,8]),mustmin=minv)
def cycle(X,Y,u):  # survival kernel of one X-then-Y cycle
    o={}
    for i,a in enumerate(X):
        for k,b in enumerate(Y):
            if a*b and u+2-i>0 and u+4-i-k>0: o[u+4-i-k]=o.get(u+4-i-k,0)+a*b
    return o
for t in range(120):
    for m,(p,q) in {0:(0,0),1:random.choice([(0,1),(1,0)]),2:random.choice([(1,1),(0,2)])}.items():
        X,Y=rl(p),rl(q); d=4-m; V=full(X,Y,m,N)
        for u in (0,1,5,9):   # rows satisfy the killed-walk equation from direct pair counting
            for j in range(d):
                chk('harm%d'%m, V[u][j]==sum(w*V[v][j] for v,w in cycle(X,Y,u).items()))
        D=[det(V[n:n+d]) for n in range(N)]
        sg=(lambda n:(-1)**(n*(d-1)))
        chk('thesis conj d=%d'%d, D[0]==1 and mono([sg(n)*D[n] for n in range(N)]))
        prev=None
        for n in range(d,N,4):
            z=solve(V[n:n+d],[F(1)]*d)
            chk('phi-hat in [0,1], decreasing',all(0<=q<=1 for q in z) and (prev is None or all(a<=b for a,b in zip(z,prev))))
            prev=z
    # a.3: X min 2, Y min 0, phi(0)=0, basis phi(1),phi(2)
    X,Y=rl(2),rl(0); s,x,y,S,Xb=seas(X,Y,N)
    V=[None,[F(1),F(0)],[F(0),F(1)]]
    for r in range(3,N+3):
        V.append([(V[r-2][j]-sum(g(s,r+2-k)*V[k][j] for k in range(1,r))+(x(r+1)*y(0)+x(r)*y(1))*V[1][j]+x(r)*y(0)*V[2][j])/s[2] for j in range(2)])
    D=[det(V[n:n+2]) for n in range(1,N)]
    chk('thesis conj 4 (a.3)',mono([(-1)**i*q for i,q in enumerate(D)]))
print(bad)
# infinite variance: H(s)=1-(1-s)+(1-s)^{3/2}/2, mean 1
mp.mp.dps=400
M=600
h=[mp.mpf(1)/2,mp.mpf(1)/4]
b=mp.mpf(3)/8   # coefficient of (1-s)^{3/2} at s^2
for k in range(2,M+3):
    h.append(b/2); b*=-(mp.mpf(3)/2-k)/(k+1)*1
x=[mp.mpf(1),mp.mpf(0)];y=[mp.mpf(0),mp.mpf(1)]
for n in range(2,M+2):
    for q in (x,y): q.append((q[n-2]-mp.fsum(h[n-i]*q[i] for i in range(1,n)))/h[0])
r=mp.findroot(lambda s:s+(1-s)**1.5/2-s*s,(-0.9,-0.3),solver='anderson',tol=1e-40); al=-1/r
print('min h',min(h)>0,'sum',mp.nstr(mp.fsum(h),8),'limits',mp.nstr(al/(1+al),10),mp.nstr(1/(h[0]*(1+al)),10))
for n in (10,50,200,M-1):
    D=x[n]*y[n+1]-y[n]*x[n+1]; print(n,mp.nstr((y[n+1]-y[n])/D,10),mp.nstr((x[n]-x[n+1])/D,10))
# AG Example 1: X~Poisson(1),Y~Poisson(2), system (8), n=150 with zero right side
mp.mp.dps=200
P=lambda l,N:[mp.e**-l*mp.mpf(l)**k/mp.factorial(k) for k in range(N)]
import own
def eightmp(X,Y,N):
    s=[mp.fsum(X[i]*Y[k-i] for i in range(k+1)) for k in range(N+5)]
    S=lambda k:mp.fsum(s[:k+1]);Xb=lambda k:1-mp.fsum(X[:k+1]);s0=s[0]
    c=[[1,0,0,-1/s0],[0,1,0,-(S(2)+Xb(2)*Y[0]+Xb(1)*Y[1])/s0],[0,0,1,-(S(1)+Xb(1)*Y[0])/s0],[0,0,0,1/s0]]
    for n in range(4,N+4):
        new=[(q[n-4]-mp.fsum(s[n-k]*q[k] for k in range(1,n)))/s0 for q in c]
        new[1]+=(X[n-1]*Y[0]+X[n-2]*Y[1])/s0; new[2]+=X[n-2]*Y[0]/s0
        for q,v in zip(c,new): q.append(v)
    return c
c=eightmp(P(1,170),P(2,170),151)
for n in (0,1,2,10,30,150):
    A=mp.matrix(3,3);bb=mp.matrix(3,1)
    for i in range(3):
        for j in range(3):A[i,j]=c[j][n+i+1]-c[j][n]
        bb[i]=-(c[3][n+i+1]-c[3][n])
    print('Ex1 n',n,'det',mp.nstr(mp.det(A),8),'phi0..2',[mp.nstr(v,6) for v in mp.lu_solve(A,bb)])
