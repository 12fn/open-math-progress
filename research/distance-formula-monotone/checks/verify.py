"""Standalone exact verifier. Run with Python 3.9+ and no third-party packages."""
import json, sys
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
from pathlib import Path

def test(b,*msg):
    if not b:
        raise ValueError(msg)

# Closed rational intervals. Division is only used with positive divisors.
class I:
    def __init__(self,a,b=None):
        self.l,self.h=F(a),F(a if b is None else b)
        test(self.l<=self.h,a,b)
    def __repr__(self):
        return '[%.14g,%.14g]'%(self.l,self.h)  # diagnostics only
    def __add__(self,o):
        o=box(o)
        return I(self.l+o.l,self.h+o.h)
    __radd__=__add__
    def __neg__(self):
        return I(-self.h,-self.l)
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return -self+o
    def __mul__(self,o):
        o=box(o)
        a=[x*y for x in (self.l,self.h) for y in (o.l,o.h)]
        return I(min(a),max(a))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=box(o)
        test(o.l>0)
        return self*I(1/o.h,1/o.l)

def box(o):
    return o if isinstance(o,I) else I(o)

def sqrt(x):
    d=10**32
    a=isqrt((x*d*d).__floor__())
    test(a*a<=x*d*d<(a+1)**2)
    return I(F(a,d),F(a+1,d))

def vec(s):
    return list(map(F,s.split()))

E=[x/2 for x in vec('4222975319/1599088274 1138125153117/1288865148844 7433983569773/139933930445920')]+vec('635916643/456882364 14505955555/28326706568 44686179629/1133068262720')
P=vec('1.320 .4415 .02656 1.392 .5121 .03944')
M=vec('1.3204 .4415 .02656 1.3919 .5121 .03944')
D=vec('1.3205')+P[1:]
B=[x/2 for x in vec('2.64086441 .883044401 .0531249537')]+vec('1.39186078 .512094674 .0394382061')
laws=dict(E=E,P=P,M=M,D=D,B=B)
m=F(3,10)
def arg(z,om=m):
    return (1-om)/om/(1+z)**3

@lru_cache(None)
def primitive(z,om):
    x=arg(z,om)
    y=x/(1+x)
    a=s=F(1)
    for j in range(1,161):
        a*=y*F(6*j-3,6*j+1)
        s+=a
    return sqrt(1/((1+z)*(1+x)))*I(s,s+a*y/(1-y))

def approx(v,z,om):
    x=arg(z,om)
    p,q=[1+x*(a+x*(b+x*c)) for a,b,c in (v[:3],v[3:])]
    return sqrt(F(1)/(1+z))*p/q

def pct(v,z,u=0,om=m):
    return 100*((approx(v,u,om)-approx(v,z,om))/(primitive(u,om)-primitive(z,om))-1)

# Polynomial arithmetic over Q in ascending order
def add(*ps):
    return [sum(p[i] for p in ps if i<len(p)) for i in range(max(map(len,ps)))]
def mul(p,*rest):
    for q in rest:
        p=add(*([0]*i+[a*b for b in q] for i,a in enumerate(p)))
    return p
def der(p):
    return [i*p[i] for i in range(1,len(p))]
def at(p,x):
    y=0
    for a in reversed(p):
        y=y*x+a
    return y

def pol(v):
    p,q=[1]+v[:3],[1]+v[3:]
    n=add(mul(p,q),mul([0,6],der(p),q),mul([0,-6],p,der(q)))
    h=add(mul(n,q),mul([2,2],q,der(n)),mul([-4,-4],n,der(q)))
    test(min(n)>0 and min(q)>0)
    return n,q,h

def local(v,x):
    n,q,_=pol(v)
    return 100*(sqrt(1+x)*at(n,x)/at(q,x)**2-1)

step=F(1,10**10)
def bin7(x,s):
    test(F(s)<x.l and x.h<F(s)+F(1,10**7),s,x)

def turn(v,row):
    a=F(row[0])
    b=a+step/100
    n,q,h=pol(v)
    test(0<a and at(h,a)<0<at(h,b))
    # Positive coefficients on n,q give separate monotonicity.
    y=100*(I(sqrt(1+a).l,sqrt(1+b).h)*I(at(n,a),at(n,b))/I(at(q,a)**2,at(q,b)**2)-1)
    bin7(y,row[1])
    return a,b

def mincheck(v,z,row,ab):
    u=F(row[0])
    w=u+step
    test(0<u<w<z and arg(z)<ab[0]<ab[1]<arg(w))
    left,right=local(v,arg(u)),local(v,arg(w))
    test(left.l>pct(v,z,u).h and right.h<pct(v,z,w).l,u,left,right)
    bin7(I(right.l,left.h),row[1])

def rounded(i,n,kind):
    twice=kind in ('double','doubleDP') and i<3
    x=E[i]*(2 if twice else 1)
    exponent=n if kind in ('dp','doubleDP') else n-1+i%3
    d=10**exponent
    if kind in ('sig','double'):
        test(1<=x*10**(i%3)<10)
    test((2*d*x).denominator!=1) # no half ties here
    return F(round(d*x),d*(2 if twice else 1))

def digits(data):
    test(set(data)=={'sig','dp','double','doubleDP'})
    test([rounded(i,4,'sig') for i in range(6)]==P)
    test([rounded(i,5 if i%3==0 else 4,'sig') for i in range(6)]==M)
    test([rounded(i,4,'double') for i in range(6)]==D)
    for kind,sgns in data.items():
        test(len(sgns)==6)
        for n,s in enumerate(sgns,1):
            if kind=='double' and n==4:
                test(s==0)
                continue
            test(s in (-1,1))
            v=[rounded(i,n,kind) for i in range(6)]
            for z in [1,3]:
                test((s*pct(v,z)).l>F(1,50 if z==1 else 100),kind,n,z)
    r=F(1,2*10**6)
    for z in [1,3]:
        test(pct([I(x-r,x+r) for x in E],z).l>F(1,50 if z==1 else 100))
    # Leave one coefficient free to gain arbitrarily many digits.
    for i in range(6):
        v=P[:]
        r=F(1,2*10**(5+i%3))
        a=rounded(i,5,'sig')
        v[i]=I(min(a,E[i]-r),max(a,E[i]+r))
        test(pct(v,3,m).h<-F(1,100),i,pct(v,3,m))

def density_signs(v,cert):
    from math import comb
    _,q,h=pol(v)
    g=add(mul(q,der(h)),mul([-3],der(q),h))
    test(len(g)==12 and g[-1]==0)
    g=g[:11]
    # Coefficients of (1+y)^10 G(y/(1+y)) and G(1+y)
    low=[sum(comb(10-i,j-i)*g[i] for i in range(j+1)) for j in range(11)]
    high=[sum(comb(i,j)*g[i] for i in range(j,11)) for j in range(11)]
    test(cert==['+++++++++++','++++++++++-'])
    for a,s in zip([low,high],cert):
        test(''.join('+' if x>0 else '-' if x<0 else '0' for x in a)==s)

def supplemental():
    # Match the primitive series through order 6, then verify the
    # independent integer form of H used in the Lean proof.
    from math import comb
    f=[F((-1)**j*comb(2*j,j),4**j*(6*j+1)) for j in range(7)]
    test(mul([1]+E[3:],f)[:7]==[1]+E[:3]+[0]*3)
    test([x*1959075026242880**3 for x in pol(E)[2]]==[0]*6+[
        87401760200190575178577934069271342321536960,
        85032688830858341502549475244674290772523120,
        17750122351090091866903446281894702151145000,
        310639070034267941688745723887640710875891])
    test(pol(P)[2][0]==-F(1,125))
    # Lean counterexamples and the small window used there.
    for om,z in [(F(10,21),F(3,100)),(F(10,21),F(31,1000)),(F(477,1000),F(3,100))]:
        test(1<=arg(z,om)<arg(0,om)<=F(11,10))
    test(local(P,F(11,10)).h<0 and F(14492,10000)**2>F(21,10))
    test([rounded(i,9,'double') for i in range(6)]==B)

def verify(c):
    supplemental()
    test(set(c)==set('signs turn unitCrossingP origin examples localAtZero min precisions density'.split()))
    test(c['signs']==dict(E='000000++++',P='--++++++++',M='------++++',D='------++++'))
    for k,s in c['signs'].items():
        test(''.join('+' if a>0 else '-' if a<0 else '0' for a in pol(laws[k])[2])==s)
    a=F(c['unitCrossingP'])
    test(a>0 and local(P,a).h<0<local(P,a+step).l)
    for k,v in laws.items():
        for i,z in enumerate([1,3]):
            bin7(pct(v,z),c['origin'][k][i])
        if k in 'PMD':
            density_signs(v,c['density'][k])
            ab=turn(v,c['turn'][k])
            for i,z in enumerate([1,3]):
                mincheck(v,z,c['min'][k][i],ab)
    bin7(pct(P,F(9,16)),c['examples'][0])
    bin7(pct(P,3,0,F(2,5)),c['examples'][1])
    for i,v in enumerate([E,P]):
        bin7(local(v,arg(0)),c['localAtZero'][i])
    digits(c['precisions'])

if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('cert.json')
    verify(json.loads(path.read_text()))
    print('PASS: signs, local extrema, endpoint and interior errors, precision tests')
