"""SECOND CERTIFICATE for L=3, different method: mpmath interval arithmetic, scaling-and-squaring Taylor,
current counted at the EXIT, and a Poisson-vector inequality (no fixed point, no contraction):
if  c_j + (hP)_j - h_j >= C for every start state j  (c_j = expected exits in one period from j), then current per period >= C."""
import sys
if not __debug__:raise SystemExit('do not run with -O: it switches the checks off')
if len(sys.argv)>1 and __name__=='__main__':raise SystemExit('unknown argument')
import itertools
from fractions import Fraction as F
from mpmath import iv,mp
import mpmath
iv.dps=40;mp.dps=40
ST=list(itertools.product((0,1),repeat=3));IX={s:i for i,s in enumerate(ST)};n=8
q=lambda x:iv.mpf(x.numerator)/iv.mpf(x.denominator)
def moves(s,r):
    a,b,c,d=r;x,y,z=s
    if x==0:yield (1,y,z),a,0
    if (x,y)==(1,0):yield (0,1,z),b,0
    if (y,z)==(1,0):yield (x,0,1),c,0
    if z==1:yield (x,y,0),d,1
def aug(r):                                      # 9x9, last coordinate = expected number of exits
    M=[[F(0)]*9 for _ in range(9)]
    for s in ST:
        for t,w,k in moves(s,r):M[IX[t]][IX[s]]+=w;M[IX[s]][IX[s]]-=w;M[8][IX[s]]+=w*k
    return M
def mul(A,B):return [[sum((A[i][k]*B[k][j] for k in range(9)),iv.mpf(0)) for j in range(9)] for i in range(9)]
def expm(r,t):
    k=8;M=[[q(x*t/2**k) for x in row] for row in aug(r)]
    nr=max(sum(abs(x)*t/2**k for x in col) for col in zip(*aug(r)));assert nr<F(1,2)
    I=[[iv.mpf(int(i==j)) for j in range(9)] for i in range(9)];S=I;P=I
    for m in range(1,31):
        P=[[x/m for x in row] for row in mul(M,P)];S=[[a+b for a,b in zip(u,v)] for u,v in zip(S,P)]
    e=F(1,2)**31/mpmath.libmp.libintmath.ifac(31)*2;e=iv.mpf([-1,1])*q(F(e))     # remainder in the l1 operator norm
    S=[[x+e for x in row] for row in S]
    for _ in range(k):S=mul(S,S)
    return S
A=(F(19,20),F(15),F(1,20),F(1));B=(F(1,20),F(15),F(19,20),F(1));t=F(1,5)
P=mul(expm(B,t),expm(A,t))
mid=mpmath.matrix(9,9)
for i in range(9):
    for j in range(9):mid[i,j]=mp.mpf(P[i][j].mid)
# h(P-I) + c = C*1, h_0=0 : solve for (h_1..h_7,C)
M=mpmath.matrix(8,8);b=mpmath.matrix(8,1)
for j in range(8):
    for i in range(1,8):M[j,i-1]=mid[i,j]-(i==j)
    M[j,7]=-1;b[j]=-mid[8,j]
z=mpmath.lu_solve(M,b);h=[F(0)]+[F(int(mpmath.nint(z[i]*10**25)),10**25) for i in range(7)];hi=[q(x) for x in h]
lo=min(( P[8][j]+sum((hi[i]*P[i][j] for i in range(8)),iv.mpf(0))-hi[j]).a for j in range(8))
up=max(( P[8][j]+sum((hi[i]*P[i][j] for i in range(8)),iv.mpf(0))-hi[j]).b for j in range(8))
Jlo=iv.mpf(lo)/q(2*t);Jup=iv.mpf(up)/q(2*t)
# exact J_av: check a stationary law and a constant-rate Poisson solution from the definition
def gauss(M,b):
    m=len(b);M=[r[:]+[x] for r,x in zip(M,b)]
    for c in range(m):
        p=next(i for i in range(c,m) if M[i][c]);M[c],M[p]=M[p],M[c];M[c]=[x/M[c][c] for x in M[c]]
        for i in range(m):
            if i!=c:M[i]=[x-M[i][c]*y for x,y in zip(M[i],M[c])]
    return [r[-1] for r in M]
G=aug((F(1,2),F(15),F(1,2),F(1)));pi=gauss([G[i][:8] for i in range(7)]+[[F(1)]*8],[F(0)]*7+[F(1)])
assert all(sum(G[i][j]*pi[j] for j in range(8))==0 for i in range(8)) and min(pi)>0
Jav=sum(G[8][j]*pi[j] for j in range(8));assert Jav==F(645,2278),'J_av'
print('J_per in [%s, %s]'%(mpmath.nstr(Jlo.a,20),mpmath.nstr(Jup.b,20)),'J_av',Jav)
assert (Jlo-q(Jav)-q(F(1131,10**7))).a>0 and (Jlo/q(Jav)-1-q(F(399,10**6))).a>0,'gain at L=3'
assert 0<=(Jup-Jlo).a and (Jup-Jlo).b<1e-20,'width'
assert (Jlo-q(F('0.2832562538372286202275'))).a>0 and (q(F('0.2832562538372286202276'))-Jup).a>0,'digits of J_per'
print('CHECK PASSED')
