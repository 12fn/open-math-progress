"""Referee's own exact check of both counterexamples. Standard library only, shares no code with verify.py.
Biomass brackets: if y is close to the equilibrium, (1-e)y and (1+e)y are strict sub/super-solutions
(checked exactly), so the unique equilibrium lies between them.
Growth brackets: Collatz-Wielandt, min (Ax)_i/x_i <= s(A) <= max (Ax)_i/x_i for x>0, A Metzler irreducible."""
from fractions import Fraction as Q
d,q=3,1
level={0:0,1:0,2:1,3:1}; und=[(0,2),(0,3),(1,3)]
def build(links=(),k=Q(0)):
    A=[[Q(0)]*4 for _ in range(4)]
    def edge(i,j,w): A[j][i]+=w; A[i][i]-=w
    for i,j in und:
        assert level[j]-level[i]==1
        edge(i,j,d+q); edge(j,i,d)
    for i,j in links:
        assert level[i]==level[j]; edge(i,j,k)
    return A
def solve(A,b):
    n=len(b); M=[r[:]+[c] for r,c in zip(A,b)]
    for c in range(n):
        p=next(i for i in range(c,n) if M[i][c]!=0); M[c],M[p]=M[p],M[c]
        M[c]=[x/M[c][c] for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[c])]
    return [r[-1] for r in M]
mul=lambda A,x:[sum(a*b for a,b in zip(r,x)) for r in A]
# hypotheses
L=build()
assert all(sum(L[i][j] for i in range(4))==0 for j in range(4))
assert L==[[-8,0,3,3],[0,-4,0,3],[4,0,-3,0],[4,4,0,-6]]
assert Q(d,d+q)**2>Q(1,2)      # the authors' strongest tabulated drift condition d>q/(sqrt2-1)
u=[Q(868,1000),Q(965,1000),Q(1091,1000),Q(1185,1000)]
r=[-a/(x*(1-x)) for a,x in zip(mul(L,u),u)]
assert r==[Q(7250,7161),Q(12200,1351),Q(199000,99281),Q(80,79)]
assert min(r)>0 and r[2]>r[3] and u[2]>1 and u[3]>1 and max(r)<=10
print('stream, drift condition, sinks, r2>r3, equilibrium: ok; r =',[float(x) for x in r])
J=[[L[i][j]+(r[i]*(1-2*u[i]) if i==j else 0) for j in range(4)] for i in range(4)]
def deriv(links):    # direct: solve J x' = -E x, sum
    E=[[b-a for a,b in zip(R,S)] for R,S in zip(L,build(links,Q(1)))]
    return sum(solve(J,[-t for t in mul(E,u)]))
D={'2->3':[(2,3)],'3->2':[(3,2)],'2<->3':[(2,3),(3,2)]}
ex={'2->3':Q(-3479916714540856267,75241988910873972000),'2<->3':Q(149913918958222039,37620994455436986000)}
for n,l in D.items():
    t=deriv(l); print("M'(0)",n,t,float(t)); assert n not in ex or ex[n]==t
assert deriv(D['3->2'])>0
def eq_bracket(links,k,e=Q(1,10**14)):
    A=build(links,k); x=[float(t) for t in u]
    Af=[[float(t) for t in R] for R in A]; rf=[float(t) for t in r]
    def newton(x):
        F=[sum(a*b for a,b in zip(Af[i],x))+rf[i]*x[i]*(1-x[i]) for i in range(4)]
        JJ=[[Af[i][j]+(rf[i]*(1-2*x[i]) if i==j else 0) for j in range(4)] for i in range(4)]
        return [a-b for a,b in zip(x,solve(JJ,F))]
    for _ in range(60): x=newton(x)
    y=[Q(t) for t in x]
    # one exact Newton correction, rounded, for large k
    for _ in range(2):
        F=[a+r[i]*y[i]*(1-y[i]) for i,a in enumerate(mul(A,y))]
        JJ=[[A[i][j]+(r[i]*(1-2*y[i]) if i==j else 0) for j in range(4)] for i in range(4)]
        y=[(a-b).limit_denominator(10**40) for a,b in zip(y,solve(JJ,F))]
    lo=[(1-e)*t for t in y]; hi=[(1+e)*t for t in y]
    assert min(lo)>0
    assert all(a+r[i]*lo[i]*(1-lo[i])>0 for i,a in enumerate(mul(A,lo)))
    assert all(a+r[i]*hi[i]*(1-hi[i])<0 for i,a in enumerate(mul(A,hi)))
    return sum(lo),sum(hi)
grid=[Q(0)]+[Q(10)**p*m for p in range(-6,7) for m in (1,2,5)]
for n,sg in (('2->3',-1),('2<->3',1)):
    B=[eq_bracket(D[n],k) for k in grid]
    ok=all((b[0]>a[1]) if sg>0 else (b[1]<a[0]) for a,b in zip(B,B[1:]))
    print(n,'certified strictly',('increasing' if sg>0 else 'decreasing'),'over',len(grid),'link rates 0..5e6:',ok); assert ok
    print('   M(0),M(.001),M(1),M(5e6)=',*[float(B[grid.index(k)][0]) for k in (0,Q(1,1000),1,5*10**6)])
# growth
g=[Q(5),Q(4),Q(1),Q(1)]
assert g[0]>g[1]>0 and g[2]==g[3]
def rho(k,g=g,links=((0,1),),it=0):
    import math
    A=build(links,k)
    for i in range(4): A[i][i]+=g[i]
    # inverse iteration in rationals with rounding
    sh=Q(6); x=[Q(1)]*4
    for _ in range(400 if it==0 else it):
        x=solve([[ (sh if i==j else 0)-A[i][j] for j in range(4)] for i in range(4)],x)
        m=max(x); x=[(t/m).limit_denominator(10**30) for t in x]
        w=[a/b for a,b in zip(mul(A,x),x)]
        if max(w)-min(w)<Q(1,10**18): break
        if min(x)>0 and max(w)-min(w)<Q(1,100): sh=max(w)+Q(1,10**3)
    assert min(x)>0
    return min(w),max(w)
G=[rho(k) for k in grid]
assert all(b[0]>a[1] for a,b in zip(G,G[1:]))
r0,r1=G[0],G[grid.index(1)]
assert Q(116,41)<r0[0]<=r0[1]<Q(1061,375) and Q(278,97)<r1[0]<=r1[1]<Q(321,112)
print('growth certified strictly increasing over the same grid; rho(0)=%.12f rho(1)=%.12f rho(5e6)=%.12f'%(r0[0],r1[0],G[-1][0]))
print('ALL PASS')
