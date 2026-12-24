"""CERTIFICATE (exact rational / directed rounding, no floats). L=3, two phases of length 1/5:
 A=(19/20,15,1/20,1), B=(1/20,15,19/20,1). Averages (1/2,15,1/2,1).
Proves J_per>J_av, and the constants used for every L>=3."""
import sys
if not __debug__:raise SystemExit('do not run with -O: it switches the checks off')
if len(sys.argv)>1 and __name__=='__main__':raise SystemExit('unknown argument')
from fractions import Fraction as F
L=3;N=8;PH=[((F(19,20),F(15),F(1,20),F(1)),F(1,5)),((F(1,20),F(15),F(19,20),F(1)),F(1,5))]
D=10**45
dn=lambda x:F((x.numerator*D)//x.denominator,D)          # round down to a multiple of 1/D
def gen(r):
    A=[[F(0)]*N for _ in range(N)]
    for s in range(N):
        n=[s>>i&1 for i in range(L)]
        def mv(t,q):A[t][s]+=q;A[s][s]-=q
        if not n[0]:mv(s+1,r[0])
        for i in range(L-1):
            if n[i] and not n[i+1]:mv(s+(1<<i),r[i+1])      # -2^i+2^(i+1)=+2^i
        if n[L-1]:mv(s-(1<<(L-1)),r[L])
    return A
def solve(A,b):
    n=len(b);M=[list(A[i])+[b[i]] for i in range(n)]
    for c in range(n):
        p=next(i for i in range(c,n) if M[i][c]!=0);M[c],M[p]=M[p],M[c];q=M[c][c];M[c]=[x/q for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]!=0:
                q=M[i][c];M[i]=[x-q*y for x,y in zip(M[i],M[c])]
    return [M[i][n] for i in range(n)]
def steady(r):
    A=gen(r);A[N-1]=[F(1)]*N;p=solve(A,[F(0)]*(N-1)+[F(1)]);assert min(p)>0 and all(sum(a*x for a,x in zip(R,p))==0 for R in gen(r))
    J=r[0]*sum(p[s] for s in range(N) if not s&1);assert J==r[L]*sum(p[s] for s in range(N) if s>>(L-1));return J,p
# entrywise lower bounds of U=e^{Gt} and V=int_0^t e^{Gs}ds by uniformisation, K=I+G/c >=0:
# e^{Gt}=sum pois_n K^n ; int_0^t e^{Gs}ds = (1/c) sum_n P(Pois(ct)>n) K^n . All terms are >=0, so rounding down and cutting gives lower bounds.
def flow(r,t,terms=60):
    G=gen(r);c=max(-G[i][i] for i in range(N));K=[[(1 if i==j else 0)+G[i][j]/c for j in range(N)] for i in range(N)];assert min(min(x) for x in K)>=0
    ct=c*t
    E=sum((ct**k)*F(1,__import__('math').factorial(k)) for k in range(terms));k=terms
    tail=ct**k/__import__('math').factorial(k)/(1-ct/(k+1));emin=dn(1/(E+tail))        # emin<=e^{-ct}
    emin_hi=1/E
    pois=[];q=F(1)
    for n in range(terms):
        pois.append(dn(emin*q));q=q*ct/(n+1)
    U=[[F(0)]*N for _ in range(N)];V=[[F(0)]*N for _ in range(N)];P=[[F(int(i==j)) for j in range(N)] for i in range(N)];cum=F(0);q=F(1);cumhi=F(0)
    for n in range(terms):
        cumhi+=emin_hi*q;q=q*ct/(n+1);tailp=max(F(0),dn(1-cumhi))                      # <= P(Pois>n)
        for i in range(N):
            for j in range(N):U[i][j]+=dn(pois[n]*P[i][j]);V[i][j]+=dn(tailp*P[i][j]/c)
        P=[[dn(sum(K[i][k]*P[k][j] for k in range(N))) for j in range(N)] for i in range(N)]
    defU=max(1-sum(U[i][j] for i in range(N)) for j in range(N));defV=max(t-sum(V[i][j] for i in range(N)) for j in range(N))
    assert 0<=defU<F(1,10**30) and 0<=defV<F(1,10**30);return U,V,defU,defV
def mul(A,B):return [[sum(A[i][k]*B[k][j] for k in range(N)) for j in range(N)] for i in range(N)]
T=sum(t for _,t in PH);avg=tuple(sum(r[i]*t for r,t in PH)/T for i in range(L+1));assert avg==(F(1,2),F(15),F(1,2),F(1))
Jav,_=steady(avg)
f=[flow(r,t) for r,t in PH];P=mul(f[1][0],f[0][0]);dP=f[0][2]+f[1][2]           # P<=true period map, column deficit<=dP
# candidate periodic law: solve (P-I)p=0 with last row replaced by sum=1, rounded; then a posteriori error
M=[[P[i][j]-(i==j) for j in range(N)] for i in range(N)];M[N-1]=[F(1)]*N
p=[dn(x) for x in solve(M,[F(0)]*(N-1)+[F(1)])];p[0]+=1-sum(p);assert min(p)>0 and sum(p)==1
res=sum(abs(sum(P[i][j]*p[j] for j in range(N))-p[i]) for i in range(N))+dP          # |Pp-p|_1 for the true map
# contraction of the true map in l1 on sum-zero vectors: 1-kappa, kappa>=sum_i min_j P_ij (lower bounds). Use n periods.
def kappa(M):return sum(min(M[i][j] for j in range(N)) for i in range(N))
Pn=P;n=1;best=None
for k in range(9):
    kp=kappa(Pn)
    if best is None or n/kp<best[0]:best=(n/kp,n,kp)
    Pn=[[dn(x) for x in r] for r in mul(Pn,Pn)];n*=2
cost,n0,kp=best                    # |e| <= cost * (per-period source) for the periodic law
assert n0==8 and F(568,1000)<kp<F(569,1000),'overlap'        # printed in proof.md
err=res*cost                       # |p-pi|_1<=err
occ=mul([[F(int(i==j)) for j in range(N)] for i in range(N)],f[0][1])
def emptytime(V,p):return sum(sum(V[i][j] for i in range(N) if not i&1)*p[j] for j in range(N))
p1=[sum(f[0][0][i][j]*p[j] for j in range(N)) for i in range(N)]
low=PH[0][0][0]*emptytime(f[0][1],p)+PH[1][0][0]*emptytime(f[1][1],p1)             # lower bound for the flux started at p
low-=2*err*T                       # start at pi instead (a0<=1, |.|_1 nonexpansive)
Jlow=low/T;fl=lambda x:'%.15f'%float(x)
print('J_av =',Jav,'=',fl(Jav));print('J_per >=',fl(Jlow));gap=Jlow-Jav;print('gap J_per-J_av >=',fl(gap),' ratio-1 >=',fl(gap/Jav));print('err',float(err),' n/kappa_n <=',float(cost),'(n=%d, kappa>=%.4f)'%(n0,float(kp)))
assert gap>F(1131,10**7) and gap/Jav>F(399,10**6),'gain at L=3'
assert F(1407,100)<cost<F(1408,100),'loss factor'
assert abs(Jlow-F('0.28325625383722862022757'))<F(1,10**22),'digits of J_per'
# every L>=3: append sites with rate Lam. |J_ext-J_3| <= avg(a0)/2*sup|e|_1, sup|e|_1 <= (n/kappa_n+1)*T*2/Lam   (proof.md, section 2)
Lam=10**6;loss=F(1,4)*(cost+1)*T*2/Lam;print('loss for Lam=10^6 <=',float(loss));assert F(301,10**8)<loss<F(302,10**8),'loss'
assert gap-loss>F(11,100000) and (gap-loss)/Jav>F(38,100000),'gain for every L'
print('CHECK PASSED')
