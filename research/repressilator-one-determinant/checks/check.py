"""Independent exact checker. Starts from the parameters of system (2); shares no code with find.py.
rdot_i = a(p_{i-1}) - x_i r_i,  pdot_i = k_i r_i - y_i p_i,  a(p) = A/(1+p^h) + L.   Rational arithmetic for all decisions."""
import sys
if sys.flags.optimize or not __debug__: sys.exit("refusing to run with -O: this program relies on assert")
from fractions import Fraction as F
import cmath, math, random
import mpmath as mp

def jacobian(n,A,L,h,x,y,k,r,p):
    "Checks the steady state exactly, then returns the 2n x 2n Jacobian, order r1..rn,p1..pn."
    assert n%2==1 and A>0 and L>=0 and h>=1 and isinstance(h,int) and min(x+y+k+r+p)>0, "parameter range"
    J=[[F(0)]*(2*n) for _ in range(2*n)]
    for i in range(n):
        q=p[i-1]
        assert A/(1+q**h)+L-x[i]*r[i]==0, "not a steady state (mRNA)"
        assert k[i]*r[i]-y[i]*p[i]==0, "not a steady state (protein)"
        J[i][i]=-x[i]; J[i][n+(i-1)%n]=-A*h*q**(h-1)/(1+q**h)**2
        J[n+i][i]=k[i]; J[n+i][n+i]=-y[i]
    return J
def charpoly(J):
    "Faddeev-LeVerrier: coefficients of det(xI-J), leading first."
    N=len(J); M=[[F(0)]*N for _ in range(N)]; c=[F(1)]
    for m in range(1,N+1):
        M=[[sum((J[i][t]*M[t][j] for t in range(N) if J[i][t]),F(0))+(c[-1] if i==j else 0) for j in range(N)] for i in range(N)]
        c.append(-sum(J[i][t]*M[t][i] for i in range(N) for t in range(N) if J[i][t])/m)
    return c
def det(M):
    "Bareiss, fraction free on integers after clearing denominators."
    M=[list(r) for r in M]; n=len(M); den=F(1)
    for i,r in enumerate(M):
        l=math.lcm(*(F(v).denominator for v in r)); M[i]=[int(v*l) for v in r]; den*=l
    s=1; prev=1
    for j in range(n-1):
        if M[j][j]==0:
            w=next((i for i in range(j+1,n) if M[i][j]),None)
            if w is None: return F(0)
            M[j],M[w]=M[w],M[j]; s=-s
        for i in range(j+1,n):
            for t in range(j+1,n): M[i][t]=(M[i][t]*M[j][j]-M[i][j]*M[j][t])//prev
        prev=M[j][j]
    return F(s*M[-1][-1])/den
def hurwitz(c):
    N=len(c)-1; return [det([[c[2*i-j] if 0<=2*i-j<=N else F(0) for j in range(1,m+1)] for i in range(1,m+1)]) for m in range(1,N+1)]
def cx(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def isqrt_up(q): return F(math.isqrt(q.numerator*10**80//q.denominator)+1,10**40)
def roots_by_discs(c):
    """Second route: N pairwise disjoint discs, each certified (exact rational bound N|P/P'|) to contain a root, none meeting the
    imaginary axis. Returns the number of discs to the right, and the largest certified lower bound for a real part."""
    N=len(c)-1; mp.mp.dps=60
    z=mp.polyroots([mp.mpf(v.numerator)/v.denominator for v in c],maxsteps=500,extraprec=400)
    D=[]
    for w in z:
        w=tuple(F(int(mp.nint(t*mp.mpf(10)**40)),10**40) for t in (mp.re(w),mp.im(w))); P=(F(0),F(0)); Q=(F(0),F(0))
        for a in c: Q=cx(Q,w); Q=(Q[0]+P[0],Q[1]+P[1]); P=cx(P,w); P=(P[0]+a,P[1])
        rad=isqrt_up(N*N*(P[0]**2+P[1]**2)/(Q[0]**2+Q[1]**2)); assert abs(w[0])>rad, "disc meets the axis"
        D.append((w,rad))
    for i in range(N):
        for j in range(i): assert (D[i][0][0]-D[j][0][0])**2+(D[i][0][1]-D[j][0][1])**2>(D[i][1]+D[j][1])**2, "discs overlap"
    return sum(w[0]>0 for w,_ in D), max(w[0]-r for w,r in D)
def routh(c):
    "Third route: sign changes in the first column of the Routh array."
    a,b=c[0::2],c[1::2]; col=[a[0]]
    while b:
        assert b[0]!=0, "singular Routh array"
        col.append(b[0]); a,b=b,[ (a[i+1]-a[0]*(b[i+1] if i+1<len(b) else 0)/b[0]) for i in range(len(a)-1)]
    return sum((u>0)!=(v>0) for u,v in zip(col,col[1:]))
def counterexample(**q):
    "Accepts only if D_{2n-1}>0 and the steady state is unstable."
    c=charpoly(jacobian(**q)); D=hurwitz(c); assert D[-2]>0, "D_{2n-1} is not positive"
    u,lo=roots_by_discs(c); assert u==routh(c), "the two counts differ"
    assert u>0 and lo>0, "the steady state is stable"
    assert min(D[:-1])<=0, "Routh-Hurwitz contradicts the root count"
    return c,D,u,lo
def ones(n): return [F(1)]*n
def unit(n,A,L,h,s=F(1)): return dict(n=n,A=F(A),L=F(L),h=h,x=ones(n),y=ones(n),k=ones(n),r=[F(s)]*n,p=[F(s)]*n)
sg=lambda D:''.join('+' if d>0 else '-' if d<0 else '0' for d in D)

# 1. the pocket example
c,D,u,lo=counterexample(**unit(5,2,0,6))
assert c==[1,10,45,120,210,252,210,120,45,10,244]
assert D[8]==10**5*(243**2-F(1024,5)*243+F(1048576,3125))*(243**2+125952*243+1048576)
print("n=5, a(p)=2/(1+p^6): signs",sg(D),"roots to the right",u,"max real part >=",float(lo)); assert u==4 and sg(D)=='++++++--++'
print("   D1..D10 =",[str(d) for d in D])
c,D,u,lo=counterexample(**unit(5,260,0,3,4)); assert u==4 and D[8]>0; print("n=5, h=3, a(p)=260/(1+p^3), s=4: also accepted; max real part >=",float(lo))
# 2. the family, system (1) with beta=1, h=6
for n in range(5,20,2):
    al=F(4*n*n+49,3*n*n); de=F(2*n*n-49,4*n*n+49); assert 0<de<1
    c,D,u,lo=counterexample(**unit(n,al*(1-de),al*de,6)); g=1+F(49,n*n)
    assert c==[math.comb(2*n,j)+(g**n if j==2*n else 0) for j in range(2*n+1)] and u==4
    print(f"family n={n}: alpha={al}, delta={de}, D_{2*n-1}>0, {u} roots to the right, max real part >= {float(lo):.5f}")
# 3. altered inputs must be rejected
bad={"wrong steady state":unit(5,3,0,6),"h=5 (gain 5/2, below the second threshold)":unit(5,2,0,5),"h=2 (stable)":unit(5,2,0,2),
     "n=3 (conjecture true)":unit(3,2,0,6),"n=7 with h=12 (between R_5 and infinity)":unit(7,2,0,12),"even n":unit(4,2,0,6)}
for name,q in bad.items():
    try: counterexample(**q)
    except AssertionError as e: print("rejected:",name,"--",e)
    else: raise SystemExit("altered input accepted: "+name)
# 4. the formula D_{2n-1}(K) = sigma^n prod_{l=1}^{n-1}(R_l+(-1)^l K), and the count, for random unequal rates
def poly(a,K):
    c=[F(1)]
    for v in a: c=[(c[i] if i<len(c) else 0)+(v*c[i-1] if i else 0) for i in range(len(c)+1)]
    c[-1]+=K; return c
def R(a,l):
    th=lambda w: sum(mp.atan(w/mp.mpf(v.numerator)*v.denominator) for v in a); lo,hi=mp.mpf(0),mp.mpf(1)
    while th(hi)<l*mp.pi: hi*=2
    for _ in range(230):
        m=(lo+hi)/2; lo,hi=(m,hi) if th(m)<l*mp.pi else (lo,m)
    return mp.fprod(mp.sqrt((mp.mpf(v.numerator)/v.denominator)**2+lo**2) for v in a)
rng=random.Random(5); tot=wrong=0; mp.mp.dps=60
for n in (3,5,7,9):
    for t in range(12):
        a=ones(2*n) if t==0 else [F(rng.randint(1,60),10) for _ in range(2*n)]; r=[R(a,l) for l in range(1,n)]
        assert all(x<y for x,y in zip(r,r[1:]))
        th=r[0::2]; Ks=[th[0]/2]+[mp.sqrt(x*y) for x,y in zip(th,th[1:])]+[th[-1]*2]
        for m,K in enumerate(Ks):
            K=F(int(K*1000)+1,1000); c=poly(a,K); d=hurwitz(c)[-2]; k=mp.mpf(K.numerator)/K.denominator
            f=mp.mpf(sum(a).numerator)**n/mp.mpf(sum(a).denominator)**n*mp.fprod(x+(-1)**l*k for l,x in enumerate(r,1))
            assert abs(mp.mpf(d.numerator)/d.denominator/f-1)<mp.mpf(10)**-40, "formula"
            u,_=roots_by_discs(c); assert u==2*m==routh(c), "count"; assert (d>0)==(m%2==0); tot+=1; w=(d>0)!=(u==0); assert w==(m>=2 and m%2==0); wrong+=w
print("formula and root count:",tot,"cases with n=3,5,7,9;",wrong,"where the test is wrong, all where predicted")
# 12 rate vectors per n; (n+1)/2 intervals each, of which 0,1,1,2 are wrong for n=3,5,7,9
assert (tot,wrong)==(12*(2+3+4+5),12*(0+1+1+2)), (tot,wrong)
# 5. thresholds, exact: sec^2(30 deg)=4/3 gives D=0
for n,K in ((3,F(4,3)**3),(9,F(4,3)**9),(15,F(4,3)**15)):
    e=F(1,10**6); d=[hurwitz(poly(ones(2*n),K*(1+t)))[-2] for t in (-e,0,e)]; assert d[1]==0 and d[0]*d[2]<0
    print(f"n={n}, K=(4/3)^{n}: D_{2*n-1}=0 exactly, signs on the two sides {sg(d)}")
# 6. n=5 closed form as a polynomial identity (degree 4: 7 points)
for K in range(7):
    K=F(K*50); assert hurwitz(poly(ones(10),K))[-2]==10**5*(K*K-F(1024,5)*K+F(1048576,3125))*(K*K+125952*K+1048576)
print("ALL CHECKS PASSED")
