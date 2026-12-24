"""Second program for the case 2 <= c <= 14 of Theorem L (proof.md, section 14), written separately, from the definitions.
Part 1: L_c by exact state sums; o = c+1 by exact root isolation; o >= c+2 by interval arithmetic in (y,t), but only up to
o = 2c+11. Larger o are covered by averaged_model_certificate.py alone.
Part 2, a test and not a proof: greedy, the best allocation (all are listed) and all local optima in 400 random averaged
networks, in floating point (Theorems K and L). Greedy is best in all of them, so this part does not test the 0.7.
Needs the Python packages sympy and mpmath."""
import sys, random, itertools, math
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from sympy import Rational as R, symbols, factorial, cancel, together, fraction, Poly, real_roots
from mpmath import iv
y=symbols('y')
def Lsym(c,x):
    r=x/c; pc=x**c/factorial(c); n=sum(k*x**k/factorial(k) for k in range(c))+pc*(c/(1-r)+r/(1-r)**2); d=sum(x**k/factorial(k) for k in range(c))+pc/(1-r)
    return cancel(together(n/d))
Ls={c:Lsym(c,y) for c in range(1,16)}
dl=(Ls[1]-Ls[2]).subs(y,R(7,10)); assert dl==R(539,351)
cases=[]
for c in range(2,15):
    n,d=fraction(cancel(together(Ls[c]-Ls[c+1].subs(y,10*y/7)))); P=Poly(n,y)
    lim=min(R(c),R(7*(c+1),10)); rt=[]
    for (a,b),m in P.intervals(eps=R(1,10**6)):
        if b>0 and a<lim and not (a<=0<=b): rt.append((a,b))
    if not rt:
        assert (Ls[c]-Ls[c+1].subs(y,10*y/7)).subs(y,lim/2)<0; print("c",c,"L_c(y) < L_{c+1}(y/0.7) for all y"); cases.append((c,"never")); continue
    a,b=min(rt); assert a>0
    # below the first root L_c < L_{c+1}(y/0.7); above it D_c is already larger than D_1(0.7) (D_c increasing)
    x=a/2; assert (Ls[c]-Ls[c+1].subs(y,10*y/7)).subs(y,x)<0
    m=(Ls[c]-Ls[c+1]).subs(y,a)-dl; assert m>0; print("c",c,"first root",float(a),"D_c there minus D_1(0.7):",float(m)); cases.append((c,"root"))
assert cases==[(2,"root")]+[(c,"never") for c in range(3,15)],cases
iv.dps=25
def LI(c,x):
    t=iv.mpf(1); s=t; m=iv.mpf(0)
    for k in range(1,c): t=t*x/k; s+=t; m+=k*t
    r=x/c; g=t*r; return (m+g*(c/(1-r)+r/(1-r)**2))/(s+g/(1-r))
def I(p): return iv.mpf(p.numerator)/iv.mpf(p.denominator)
from fractions import Fraction as F
assert all(abs(float(LI(c,iv.mpf(k)*c/4).mid)-float(Ls[c].subs(y,R(k*c,4))))<1e-12*c for c in range(1,16) for k in (1,2,3))
boxes=0
for c in range(2,15):
    for o in range(c+2,2*c+12):
        st=[(F(0),F(c),F(1,2),F(7,10))]
        while st:
            a,b,s,t=st.pop()                 # y in [a,b], t in [s,t]
            ok=False; r1=a/t; r2=b/s
            if a==0 and b<=F(1,4): ok=(LI(c,I(b))/I(b)).b<(iv.mpf(10)/7).a         # L_c(y)/y<1/0.7 <= rho/y <= L_o/y
            if not ok and r1>=o: ok=True
            if not ok and a>0:
                if (LI(c,I(a))-LI(c+1,I(a))).a>float(dl)+1e-12: ok=True
                elif b<c and LI(c,I(b)).b<LI(o,I(r1)).a: ok=True
                elif r2<o-1 and ((LI(o-1,I(r2))-LI(o,I(r2)))/I(r2)**2).b<((LI(c,I(a))-LI(c+1,I(a)))/I(a)**2).a: ok=True
            if ok: boxes+=1; continue
            assert b-a>F(1,10**4) or t-s>F(1,10**4),(c,o,float(a),float(s))
            if b-a>=2*(t-s) or a==0: m=(a+b)/2; st+=[(a,m,s,t),(m,b,s,t)]
            else: m=(s+t)/2; st+=[(a,b,s,m),(a,b,m,t)]
print("o from c+2 to 2c+11:",boxes,"interval boxes"); assert boxes==2800,"boxes"
# Part 2
def L(c,x):
    if x>=c: return float('inf')
    t=1.; s=1.; m=0.
    for k in range(1,c): t*=x/k; s+=t; m+=k*t
    r=x/c; g=t*r; return (m+g*(c/(1-r)+r/(1-r)**2))/(s+g/(1-r))
def rate(c,rho,N):
    lo,hi=0.,min(a/b for a,b in zip(c,rho))
    for _ in range(60):
        m=(lo+hi)/2
        if sum(L(a,b*m) for a,b in zip(c,rho))<N: lo=m
        else: hi=m
    return lo
rnd=random.Random(5); worst=1; bad=0; nloc=0
for trial in range(400):
    M=rnd.randint(2,5); rho=[rnd.choice([1,1,2,3,5])*rnd.uniform(.2,1) for _ in range(M)]; X=rnd.randint(1,6 if M<5 else 5); N=rnd.choice([.5,2,6,20])*rnd.uniform(.5,1.5)*M/2
    al=[tuple(1+q for q in v) for v in itertools.product(range(X+1),repeat=M) if sum(v)==X]
    val={a:rate(a,rho,N) for a in al}; best=max(val.values())
    g=(1,)*M
    for _ in range(X): g=max((tuple(g[i]+(i==j) for i in range(M)) for j in range(M)),key=lambda a:rate(a,rho,N))
    worst=min(worst,val[g]/best); assert math.isfinite(best) and best>0 and val[g]>=.7*best
    for a in al:
        nb=[tuple(a[k]+(k==i)-(k==j) for k in range(M)) for i in range(M) for j in range(M) if i!=j and a[j]>1]
        if all(val[b]<=val[a]*(1+1e-11) for b in nb): nloc+=1; assert val[a]>=best*(1-1e-7),(rho,N,a)
print("400 random averaged networks: worst greedy ratio",worst,"; local optima",nloc,"all globally best"); assert nloc==400 and worst>1-1e-9,(nloc,worst)
print("CHECK PASSED")
