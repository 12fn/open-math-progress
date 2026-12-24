"""Interval arithmetic of its own (dyadic integers, 400 bits; no library): the two-group example of 5.5 has at least 4 turns, and a
three-group example with paces 1, 2, 3 has at least 8.
Written by the referee session; the assertions were added for this page."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("this program takes no arguments")
import sys
from fractions import Fraction as Fr
P=400;S=1<<P
class I:
    def __init__(s,a,b=None): s.a=a; s.b=a if b is None else b; assert s.a<=s.b
    @staticmethod
    def q(x): x=Fr(x); n=x.numerator*S; d=x.denominator; return I(n//d,-((-n)//d))
    def __add__(s,o): return I(s.a+o.a,s.b+o.b)
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-o)
    def __mul__(s,o):
        c=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; return I(min(c)>>P,-((-max(c))>>P))
    def inv(s): assert s.a>0; return I(S*S//s.b,-((-S*S)//s.a))
def expP(n): # exp of scaled integer n>=0 , enclosure
    k=max(0,n.bit_length()-P+8); x=I(n>>k,-((-n)>>k)); s=I(S);t=I(S)
    for j in range(1,80):
        t=t*x; t=I(t.a//j,-((-t.b)//j)); s=s+t
    s=I(s.a,s.b+2*t.b)      # x<=2^-7: tail < 2*last term
    for _ in range(k): s=s*s
    return s
def exp(x):
    lo=expP(x.a) if x.a>=0 else expP(-x.a).inv(); hi=expP(x.b) if x.b>=0 else expP(-x.b).inv()
    return I(lo.a,hi.b)
def mu(gr,t):   # gr: (a,b,log-weight as interval)
    t=I.q(t);N=I(0);D=I(0);X=[]
    for a,b,lw in gr:
        h=I.q(a)*exp(I.q(b)*t); X.append((h,lw-h*(I.q(b).inv())))
    m=X[0][1]
    for x in X[1:]:
        if x[1].a>m.a: m=x[1]
    for h,l in X:
        w=exp(l-I(m.a)); N=N+h*w; D=D+w
    return N*D.inv()
f=lambda x:'[%.10g, %.10g]'%(x.a/S,x.b/S)
def ln(q): # verified log
    import math; g=Fr(math.log(q)); e=Fr(1,10**12); lo=I.q(g-e);hi=I.q(g+e); assert exp(lo).b<I.q(q).a and exp(hi).a>I.q(q).b
    return I(lo.a,hi.b)
def chain(gr,ts):
    v=[mu(gr,t) for t in ts]; s=[]
    for t,x in zip(ts,v): print('  t',t,f(x))
    for x,y in zip(v,v[1:]):
        s.append(1 if x.b<y.a else -1 if x.a>y.b else 0)
    return s
D=lambda s:Fr(s)
g2=[(D('0.0033'),1,I(0)),(D('0.000134'),D('1.25'),ln(Fr('0.0013')))]
s=chain(g2,[D(x) for x in('5','7.7224','8.2019','13.6923','13.7060','14')]); s2=s; print('two groups signs',s,'certified 4 turns at least:',s==[1,-1,1,-1,1])
# three groups by the construction: h_i=K e^{b_i t}, b=(1,2,3), beta_1=1/b1, beta_j: L_j(0)=L_{j-1}(0)+eps_j
b=(1,2,3);eps=(Fr(1,20),Fr(1,2000));K=Fr(20000)
beta=[Fr(1)];
for j in (1,2): beta.append(beta[-1]-Fr(1,b[j-1])+Fr(1,b[j])+eps[j-1])
g3=[(K,bb,I.q(K*x)) for bb,x in zip(b,beta)]
import math
Lf=lambda i,t: float(beta[i])-math.exp(b[i]*t)/b[i]
def root(i,j,lo,hi):
    g=lambda t:Lf(j,t)-Lf(i,t)
    for _ in range(80):
        m=(lo+hi)/2
        if g(lo)*g(m)<=0: hi=m
        else: lo=m
    return lo
sw=[root(0,1,-3,0),root(1,2,-1,0),root(1,2,0,1),root(0,1,0,2)]; print('switch times',sw)
ts=[sw[0]-1]
for x,dl in zip(sw,(.02,.003,.003,.02)): ts+= [x-dl,x+dl]
ts+=[sw[-1]+.5]
s=chain(g3,[Fr(round(t*10**4),10**4) for t in ts]); print('three groups signs',s,'certified 8 turns at least:',s==[1,-1]*4+[1])
assert s2 == [1, -1, 1, -1, 1], "two groups: 4 turns not certified"
assert s == [1, -1]*4+[1], "three groups: 8 turns not certified"
print("referee_intervals: PASSED")
