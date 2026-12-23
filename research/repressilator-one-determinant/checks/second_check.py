"""Second program, written apart from check.py and from the referees' programs. It tests the statements of extension.md
and some numbers of proof.md and README.md. Signs, determinants and root counts are exact (rational numbers). The thresholds R_l
used to CHOOSE a value of K are 40-digit numbers. The last part integrates the five-gene system in floating point: an illustration.
When this page was built, the printed statements were turned into assertions, and parts 3, 5, 6, 7 and 8 were added."""
import sys
if sys.flags.optimize or not __debug__: sys.exit("refusing to run with -O: this program relies on assert")
from fractions import Fraction as F
import math, random
import mpmath as mp
mp.mp.dps=40
def poly(r,K):
    c=[F(1)]
    for a in r:
        c=[(c[i] if i<len(c) else 0)+a*(c[i-1] if i else 0) for i in range(len(c)+1)]
    c[-1]+=K; return c
def det(M):
    M=[[F(x) for x in r] for r in M]; n=len(M); d=F(1)
    for k in range(n):
        p=next((i for i in range(k,n) if M[i][k]!=0),None)
        if p is None: return F(0)
        if p!=k: M[k],M[p]=M[p],M[k]; d=-d
        d*=M[k][k]
        for i in range(k+1,n):
            f=M[i][k]/M[k][k]
            if f: M[i]=[x-f*y for x,y in zip(M[i],M[k])]
    return d
def H(c,rows,cols):
    N=len(c)-1; return [[c[2*i-j] if 0<=2*i-j<=N else F(0) for j in cols] for i in rows]
def dets(c): return [det(H(c,range(1,n+1),range(1,n+1))) for n in range(1,len(c))]
sg=lambda D:''.join('+' if d>0 else '-' if d<0 else '0' for d in D)
def right(D):
    "number of roots with positive real part, exact: Routh's sign changes in 1, D_1, D_2/D_1, D_3/D_2, ..."
    assert all(D), "a determinant is zero"
    q=[F(1),D[0]]+[y/x for x,y in zip(D,D[1:])]; return sum((x>0)!=(y>0) for x,y in zip(q,q[1:]))
def right_numeric(c):
    r=mp.polyroots([mp.mpf(x.numerator)/x.denominator for x in c],maxsteps=2000,extraprec=400); return sum(1 for z in r if mp.re(z)>0)
def thresh(r,l):
    f=lambda w: sum(mp.atan(w/mp.mpf(a.numerator)*a.denominator) for a in r)-l*mp.pi
    lo,hi=mp.mpf(0),mp.mpf(10)**6
    for _ in range(150):
        m=(lo+hi)/2
        if f(m)<0: lo=m
        else: hi=m
    v=mp.mpf(1)
    for a in r: v*=mp.sqrt(mp.mpf(a.numerator)**2/a.denominator**2+lo**2)
    return v

# 1. Proposition C, n = 7
WORD={10:'++++++++--++++',4:'++++++++++--++'}
VAL={10:(-286190302684316665643008,199113492824823702645909642989568,223805833174194630039638470686066328248448),
     4:(921808593498826342400,-483448834974095955575439360,24338193348661399109112149573632)}
def gene7(h): return F(h,2)**7        # a(p) = 2/(1+p^h), steady state 1, slope -h/2 at each of the 7 genes
for ex,h in (('a',10),('b',4)):
    K=gene7(h); c=poly([F(1)]*14,K); D=dets(c)
    assert sg(D)==WORD[h], "Proposition C, sign word: "+sg(D)
    assert (D[8],D[10],D[12])==VAL[h], "Proposition C, values"
    assert right(D)==right_numeric(c)==4, "Proposition C, root count"
    print(f"Proposition C ({ex}), n=7, h={h}, K={K}: {sg(D)}, D_9, D_11, D_13 as printed, 4 unstable roots")
D=dets(poly([F(1)]*14,F(9,5)**7)); assert F(30,1+3**2)==3 and F(30*2*3,(1+3**2)**2)==F(9,5) and sg(D)==WORD[4] and right(D)==4
print("n=7, gain 9/5 per gene (h=2, a=30/(1+p^2), steady state 3): the word of example (b), 4 unstable roots")
# 2. the five-gene example
D=dets(poly([F(1)]*10,F(243)))
assert D==[10,330,21120,1812096,154632192,14454485760,-3566730365440,-523269821209520,30502945385685152,7442718674107177088]
assert right(D)==4; print("n=5, K=243: D_1..D_10 as printed,",sg(D)+", 4 unstable roots")
# 3. gains per gene printed in the README: sec^2(l pi/2n)
TAB={3:"1.3333",5:"1.1056 2.8944",7:"1.0521 1.6360 5.3119",9:"1.0311 1.3333 2.4203 8.5486",
     11:"1.0207 1.2086 1.7508 3.4212 12.5987",13:"1.0147 1.1438 1.4764 2.2741 4.6303 17.4605"}
for n,t in TAB.items(): assert ' '.join('%.4f'%(1/math.cos(l*math.pi/(2*n))**2) for l in range(1,n-1,2))==t, (n,"table")
print("table of gains per gene: n =",*TAB)
# 4. Lemma B with powers of ten as fast rates, one rate at a time, up to n = 9
for h in (10,4):
    r=[F(1)]*14; K=gene7(h)
    for t in range(1,5):
        b=F(10)**(4*t); r.append(b); K*=b; D=dets(poly(r,K))
        assert sg(D)=='+'*t+WORD[h], "Lemma B, sign word: "+sg(D)
        assert right(D)==4, "Lemma B, root count"
print("Lemma B: both examples carried to n=8 and n=9, sign words and 4 unstable roots as claimed")
# 5. Proposition A at K = R_1 exactly: n = 3, unit rates, K = (4/3)^3, w^2 = 1/3
c=poly([F(1)]*6,F(4,3)**3); g=[c[0],c[1]]
for m in range(2,5): g.append(c[m]-g[m-2]/3)
assert c[5]==g[3]/3 and c[6]==g[4]/3, "P is not divisible by z^2+1/3"
D,G=dets(c),dets(g); assert D[:4]==G and min(G)>0 and D[4]==D[5]==0
print("Proposition A at K=R_1, n=3: P=(z^2+1/3)G, D_i(P)=D_i(G)>0 for i<=4, D_5=D_6=0")
# 6. Proposition A just above R_1, random rates
random.seed(3); count=0
for n in (3,5,7,9):
    for _ in range(4):
        r=[F(random.randint(1,60),random.randint(1,20)) for _ in range(2*n)]
        R1=thresh(r,1); K,L=(F(int(R1*(1+s*mp.mpf(10)**-9)*10**20),10**20) for s in (1,-1))
        D=dets(poly(r,K)); assert sg(D)=='+'*(2*n-2)+'--', "Proposition A: "+sg(D)
        assert right(D)==2; D=dets(poly(r,L)); assert min(D)>0; count+=1
assert count==16; print("Proposition A: 16 random rate vectors, n=3,5,7,9; just below R_1 all determinants are positive")
# 7. Proposition D: D_1..D_n without K; D_{n+1} grows with K; both sets decide; planted: leaving out a last member must fail
cases=0; lost=set()
def run(n,r,K):
    global cases
    D=dets(poly(r,K)); stable=right(D)==0
    assert stable==(min(D)>0) and min(D[:n+1])>0
    for S in (range(n+2,2*n,2),range(n+3,2*n+1,2)):
        assert len(S)==(n-1)//2 and stable==all(D[i-1]>0 for i in S), "Proposition D"
        for i in S:
            if not stable and all(D[j-1]>0 for j in S if j!=i): lost.add((n,2*n-i))
    cases+=1
for n in (3,5,7,9):
    for t in range(5):
        r=[F(1)]*(2*n) if t==0 else [F(random.randint(1,60),10) for _ in range(2*n)]
        c0=poly(r,0); D0=dets(c0); M=det(H(c0,range(1,n+1),[1]+list(range(3,n+2)))); assert M>=0
        th=[thresh(r,l) for l in range(1,n-1,2)]
        for K in [th[0]/2,th[0]*(1+mp.mpf(10)**-6)]+[mp.sqrt(x*y) for x,y in zip(th,th[1:])]+[2*th[-1]]:
            K=F(int(K*10**12),10**12); D=dets(poly(r,K)); assert D[:n]==D0[:n] and D[n]==D0[n]+K*M>0, "D_{n+1}"
            run(n,r,K)
for h in (10,4): run(7,[F(1)]*14,gene7(h))
assert cases==5*(3+4+5+6)+2, cases
for n in (5,): assert {j for m,j in lost if m==n}=={0,1,2,3}   # D_{2n-j}: neither member of {7,9} or {8,10} can go
assert {j for m,j in lost if m==7}=={0,1,2,3,4,5}, lost         # nor any member of {9,11,13} or {10,12,14}
print(f"Proposition D: {cases} cases with n=3,5,7,9; both sets always decide; for n=5 and n=7 no member can be dropped")
# 8. illustration in floating point: the five-gene system started near the steady state
def f(x): return [2/(1+x[5+(i-1)%5]**6)-x[i] for i in range(5)]+[x[i]-x[5+i] for i in range(5)]
x=[1.0]*10; x[0]=1.01; dt=0.01; lo,hi=9.0,0.0
for s in range(30000):
    k1=f(x); k2=f([u+dt/2*v for u,v in zip(x,k1)]); k3=f([u+dt/2*v for u,v in zip(x,k2)]); k4=f([u+dt*v for u,v in zip(x,k3)])
    x=[u+dt/6*(a+2*b+2*c+d) for u,a,b,c,d in zip(x,k1,k2,k3,k4)]
    if s>=20000: lo=min(lo,x[5]); hi=max(hi,x[5])
assert abs(lo-0.045)<0.002 and abs(hi-1.993)<0.002, (lo,hi)
print(f"illustration: started 1% off the steady state, protein 1 keeps moving between {lo:.3f} and {hi:.3f}")
print("ALL STATEMENTS CONFIRMED")
