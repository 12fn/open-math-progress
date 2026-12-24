"""Certificate for Theorem L (proof.md, section 14), greedy reaches at least 0.7 of the best rate in the averaged model: all
finite cases of the proof, parts (A) to (D). Exact fractions; monotonicity on cells; signs of polynomials on (0,1) by the
coefficients after v = w/(1+w). The asserts carry the proof."""
import sys
from fractions import Fraction as F
from math import factorial
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
def E(c,y): return sum((c-k)*y**k/F(factorial(k)) for k in range(c))
def Q(c,y): assert 0<=y<c; return y**(c+1)/F(factorial(c-1))/((c-y)*E(c,y))     # mean number waiting
def L(c,y): return y+Q(c,y)
def D(c,y): return Q(c,y)-Q(c+1,y)
th=F(7,10); dl=D(1,th); print("D1(0.7) =",dl,float(dl)); assert F(9,70)*(15-F(7,3))>dl
# (A) 2<=c<=14
least=9; boxes=0; mo=0
for c in range(2,15):
    lo,hi=F(0),F(c)                                   # ys: a rational with D_c(ys) > D1(0.7), close to the root
    for _ in range(14):
        m=(lo+hi)/2
        if D(c,m)>dl: hi=m
        else: lo=m
    ys=hi; assert D(c,ys)>dl
    lo2,hi2=F(0),ys                                   # y0: L_c(y0) <= y0/0.7
    for _ in range(14):
        m=(lo2+hi2)/2
        if L(c,m)<=m/th: lo2=m
        else: hi2=m
    y0=lo2; assert L(c,y0)<=y0/th
    st=[(y0,ys)]                                      # o=c+1, t=0.7
    while st:
        u,v=st.pop()
        if u/th>=c+1: continue                        # not even feasible
        g=L(c+1,u/th)-L(c,v)
        if g>0: least=min(least,g); boxes+=1
        else:
            assert v-u>F(1,10**6),("a case fails",c,c+1,float(u)); m=(u+v)/2; st+=[(u,m),(m,v)]
    o=c+2                                             # o>=c+2, t in [1/2,0.7]
    while True:
        if 2*ys<o-1 and D(o-1,2*ys)/(2*ys)**2<D(c,y0)/y0**2: break    # then the same for every larger o
        st=[(y0,ys,y0/th,2*ys)]
        while st:
            u,v,r,s=st.pop()
            if s<=u/th or r>=2*v or r>=o: continue    # outside y/0.7 < rho < 2y, or infeasible
            if L(o,r)>=L(c,v): boxes+=1; continue
            if s<o-1 and D(o-1,s)/s**2<D(c,u)/u**2: boxes+=1; continue
            assert max(v-u,s-r)>F(1,10**5),("a case fails",c,o,float(u),float(r))
            if v-u>=s-r: m=(u+v)/2; st+=[(u,m,r,s),(m,v,r,s)]
            else: m=(r+s)/2; st+=[(u,v,r,m),(u,v,m,s)]
        o+=1
    mo=max(mo,o)
print("(A) c=2..14 done,",boxes,"cells, least gap for o=c+1:",float(least),"; o up to",mo)
assert (boxes,mo)==(129,27),"cells"
# polynomials as coefficient lists
def mul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def add(a,b,s=1):
    n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(n)]
def der(a): return [i*a[i] for i in range(1,len(a))]
def positive01(p):      # p>0 on the open interval (0,1): v=w/(1+w), all coefficients >=0, one >0
    n=len(p)-1; r=[F(0)]; from math import comb
    q=[F(0)]*(n+1)
    for i,x in enumerate(p):
        for j in range(n-i+1): q[i+j]+=x*comb(n-i,j)
    return all(x>=0 for x in q) and any(x>0 for x in q)
def ratD(c,b):          # D_c(b v) = num/den as polynomials in v
    def q(c): return [F(0)]*(c+1)+[F(b)**(c+1)/factorial(c-1)], mul([F(c),F(-b)],[(c-k)*F(b)**k/factorial(k) for k in range(c)])
    n1,d1=q(c); n2,d2=q(c+1); return add(mul(n1,d2),mul(n2,d1),-1),mul(d1,d2)
n1,d1=ratD(1,1); assert F(sum(x*F(7,10)**i for i,x in enumerate(n1)))/sum(x*F(7,10)**i for i,x in enumerate(d1))==dl
# (B) D_1(rho/2) > D_2(rho) on (0,1]
nb,db=ratD(2,1); nh,dh=ratD(1,F(1,2)); g=add(mul(nh,db),mul(nb,dh),-1); assert positive01(g) and sum(g)>0; print("(B) ok")
# (C) R_b(v)=D_b(bv)/D_1(v) increasing on (0,1) for 2<=b<=B0
B0=40
for b in range(2,B0+1):
    n,d=ratD(b,b); A=mul(n,d1); Bq=mul(d,n1)
    # strip common factor v^2 (1-v)
    while A[0]==0 and Bq[0]==0: A=A[1:];Bq=Bq[1:]
    w=add(mul(der(A),Bq),mul(A,der(Bq)),-1); 
    while w[0]==0: w=w[1:]
    assert positive01(w),b
assert b==40
print("(C) ok for b = 2 ..",B0)
# (D) b>B0
b=B0+1; q=Q(b,th*b); print("(D) Q_b(0.7b) at b =",b,":",float(q),"; D_1(1/4) =",float(D(1,F(1,4)))); assert q<D(1,F(1,4))
def expbounds(x,n=30):   # rational bounds for exp(x), 0<x<1
    lo=sum(x**k/F(factorial(k)) for k in range(n)); return lo,lo+2*x**n/F(factorial(n))
l1,l2=F(3566,10000),F(3567,10000); assert expbounds(l1)[1]<1/th<expbounds(l2)[0]        # l1 < ln(1/0.7) < l2
k=D(1,F(1,2))*4; l3=F(6245,10000); assert expbounds(l3)[0]>k                            # ln k < l3
f=b*(l1-F(3,10))-l3-2*l2; print("    exponent margin at t=0.7:",float(f)); assert f>0 and th<1-F(2,b)
print("CHECK PASSED")
