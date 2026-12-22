"""Standalone mathematical checker. Python 3.9+, standard library, no floats.
Run python verify.py [boxes.json]. No assert statements used for acceptance."""
from fractions import Fraction as Q
from math import isqrt, factorial
import json, sys

def need(cond,why):
    if not cond:raise ValueError(why)

S=10**32
N=100
def floor(x):return x.numerator*S//x.denominator
def ceil(x):return -floor(-x)

def coefficients(cap):
    # Euler transform, one multiset factor per size. Optionally track arity.
    p=[0]*(N+1)
    a=[[0]*N for _ in range(4 if cap else 1)]
    a[0][0]=1
    for n in range(1,N+1):
        p[n]=sum(t[n-1] for t in a)
        for w in range(N-1,n-1,-1):
            coeff=1
            for mult in range(1,min(w//n,3 if cap else N)+1):
                coeff=coeff*(p[n]+mult-1)//mult
                offset=mult if cap else 0
                for d in range(offset,len(a)):
                    a[d][w]+=a[d-offset][w-n*mult]*coeff
    return p

def sub(p,q):
    # Bound P(q) on both sides and q P'(q) above.
    need(0<q<Q(1,4),'plane majorant')
    qlo,qhi=floor(q),ceil(q)
    t=4*Q(qhi,S)
    need(t<1,'rounded majorant')
    tail=t**(N+1)*(N+1-N*t)/(4*(1-t)**2)
    zlo=zhi=dhi=0
    for n in reversed(range(1,N+1)):
        zlo=qlo*(zlo+S*p[n])//S
        zhi=(qhi*(zhi+S*p[n])+S-1)//S
        dhi=(qhi*(dhi+S*n*p[n])+S-1)//S
    return zlo,zhi+ceil(tail),dhi+ceil(tail)

def radical(i,j,den):return isqrt(S*S*(i+j-2)//den)
def fbox(i,j):
    r=radical(i,j,i*j)-radical(i,j,i+j)
    return r-1,r+1

def checkcase(key,b):
    label=key[0]=='L'
    cap=key[1]=='4'
    K=1 if label else 42
    M=4 if cap else 34
    need(set(b)=={'x','y','mu'},'keys')
    L,U=map(Q,b['x'])
    l,u=map(Q,b['y'])
    low,high=map(Q,b['mu'])
    need(0<L<U<Q(1,2) and 0<l<=u and low<high<0,'box signs')
    p=coefficients(cap) if not label else None
    P=[0,floor(l)]
    A=[0,ceil(u)]
    D=[0,0]
    for k in range(2,K+1):
        P.append(sub(p,L**k)[0])
        _,a,d=sub(p,U**k)
        A.append(a)
        D.append(d)
    rem=0 if label or cap else U**(K+1)/(1-U)/(1-4*U**(K+1))**2
    if not cap:
        need(l==u==1,'critical height')
        g=Q(1)+sum(Q(P[h],h*S) for h in range(2,K+1))
        G=Q(1)+sum(Q(A[h],h*S) for h in range(2,K+1))+rem
        def poly(z):return sum(z**i/factorial(i) for i in range(32))
        need(G<2 and L*(poly(G)+2*G**32/factorial(32))<1<U*poly(g),'radius')
        denom=1+sum(Q(d,S) for d in D)+rem
    else:
        a,c=(Q(P[2],S),Q(P[3],S)) if not label else (Q(0),Q(0))
        A2,C=(Q(A[2],S),Q(A[3],S)) if not label else (Q(0),Q(0))
        def F(x,y,r,s):return x*(1+y+(y*y+r)/2+(y**3+3*y*r+2*s)/6)-y
        def derivative(x,y,r):return x*(1+y+(y*y+r)/2)-1
        need(derivative(U,l,A2)<0<derivative(L,u,a),'height')
        need(F(L,l,A2,C)<0 and F(U,l,a,c)+derivative(U,l,a)*(u-l)>0,'minimum')
        denom=u if label else u+U*((1+u)*Q(D[2],S)+Q(D[3],S))
    # q[k][i] lower bounds S times the planted series of degree i.
    q={}
    for k in range(1,K+1):
        row=[0,floor(L**k)]
        for i in range(2,M+1):
            row.append(sum(row[i-h]*P[k*h] for h in range(1,min(i-1,K//k)+1))//((i-1)*S))
        q[k]=row
    for sign in (1,-1):
        weights={}
        for i in range(2,M+1):
            for j in range(1,M+1):
                a,b1=fbox(i,j)
                weights[i,j]=S+(a if sign==1 else -b1)
                need(weights[i,j]>=0,'shift')
        B={}
        for k in range(K,0,-1):
            r=q[k]
            H=sum(weights[i,j]*sum(r[i-h]*q[k*h][j] for h in range(1,min(i-1,K//k)+1))
                  for i,j in weights)//(S*S)
            def C(h):return sum(r[1:M-h+1])
            Z=H+sum(C(h)*B[k*h] for h in range(2,min(K//k,M-1)+1))//S
            if k>1:
                need(C(1)<S,'subcritical')
                B[k]=S*Z//(S-C(1))
        bound=Q(Z,S)/denom-1
        need(bound>(low if sign==1 else -high),'mean bound '+str(sign))
    print(key,'verified',*b['mu'])

def extra(limits=None):
    # Junction estimates, witness for variance and positive construction.
    def I(i,j):
        a,b=fbox(i,j)
        return Q(a,S),Q(b,S)
    def small(i,j):return I(i,j)[0]
    def big(i,j):return I(i,j)[1]
    need(small(2,3)+2*small(1,3)>big(1,2)+2*big(2,2),'fork')
    need(49*small(1,50)+small(2,50)+3*small(2,3)>Q(1,1000),'reservoir')
    for i in [3,4]:
        need(big(1,2)+big(2,i)<small(1,i)-Q(4,100),'pendant')
        for j in [3,4]:
            need(big(i,j)<small(i,2)+small(j,2),'internal')
        for r in range(1,i+1):
            lo,hi=[(i-r)*a+r*b for a,b in zip(I(1,i),I(2,i))]
            if limits is None:limits={(3,1):(15128,15130),(4,1):(16489,16491),
                    (3,2):(-2560,-2558),(4,2):(-3593,-3590),
                    (3,3):(-20248,-20246),(4,3):(-23677,-23672),
                    (4,4):(-43757,-43754)}
            a,b=limits[i,r]
            need(a<100000*lo<=100000*hi<b,'charge '+str((i,r)))
    # Integer consequences of the table in Theorem 3.
    need(20246-16491==3755 and 43754-2*16491==10772,'charges')
    need(3755*18>65964 and 65964-3755*17==2129,'budget')
    need(2*2558-3755==1361 and 2*10772-3*3755==10279 and
         2*4000-3755==4245 and 1361*2>2129,'slack')
    need(32982-2558-8*3755==384 and min(16491-15130,3590-2558,23672-20246)>384,
         'unique leading types')
    need(10*16489-8*20248-2560>0,'positive leading term')
    print('local inequalities verified')

if __name__=='__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'boxes.json') as f:data=json.load(f)
    need(set(data)=={'UA','U4','LA','L4'},'models')
    for k,b in data.items():checkcase(k,b)
    extra()
