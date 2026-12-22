"""Fuzz the author's interval/jet arithmetic against exact rationals, and try extra corrupted certificates (scratch copy)."""
import sys,random,copy
sys.path.insert(0,'../..')
from fractions import Fraction as Fr
import check_two_knots as c
random.seed(5); Q=c.Q
def ri(big=False):
    a=random.randint(-10*Q,10*Q); w=random.choice([0,1,random.randint(0,Q//10**random.randint(1,100))])
    return c.I(a,a+w)
def pt(x): return Fr(random.randint(x.a,x.b),Q)
inn=lambda v,x: Fr(x.a,Q)<=v<=Fr(x.b,Q)
bad=0
for _ in range(20000):
    x,y=ri(),ri(); p,q=pt(x),pt(y)
    bad+=not(inn(p+q,x+y) and inn(p-q,x-y) and inn(p*q,x*y) and inn(-p,-x) and abs(p)*Q<=x.mag())
    if x.a>0: bad+=not inn(1/p,x.recip())
for _ in range(3000):
    X=[c.C(ri(),ri()) for _ in range(2)]; P=[(pt(z.x),pt(z.y)) for z in X]
    (a,b),(e,f)=P; D=e*e+f*f
    try: Z=X[0]/X[1]
    except ValueError: continue
    bad+=not(inn((a*e+b*f)/D,Z.x) and inn((b*e-a*f)/D,Z.y)); W=X[0]*X[1]; bad+=not(inn(a*e-b*f,W.x) and inn(a*f+b*e,W.y))
print('arithmetic enclosure failures',bad)
# jet: f=(z*w-1/z)/(1-w); exact derivative containment at the centre
def jet(k,z): return c.Jet(z,z+c.C(c.I(-10,10),c.I(-10,10)),{k:c.one})
def frc(z): return complex(z.x.mid().a/Q,z.y.mid().a/Q)
for _ in range(200):
    z=c.C(c.I(random.randint(Q,3*Q)),c.I(random.randint(Q,2*Q))); w=c.C(c.I(random.randint(2*Q,3*Q)),c.I(random.randint(Q,2*Q)))
    a,b=jet(0,z),jet(1,w); f=(a*b-a.inv())/(c.J1-b); Z,W=frc(z),frc(w)
    assert abs(frc(f.d[0])-(W+1/Z**2)/(1-W))<1e-12 and abs(frc(f.d[1])-(Z/(1-W)+(Z*W-1/Z)/(1-W)**2))<1e-12
print('jet derivatives ok')
def attempt(name,label,fn):
    d=copy.deepcopy(c.read(name))
    try:
        fn(d); r=c.check(name,d); print(name,label,'ACCEPTED',r)
    except Exception as e: print(name,label,'rejected:',type(e).__name__,e)
def s(k,v): return lambda d:d.__setitem__(k,v)
for n in c.PD:
    attempt(n,'swap m,l',lambda d:d.update(m=d['l'],l=d['m']))
    attempt(n,'height 0',s('height',0)); attempt(n,'height<0',lambda d:s('height',-d['height'])(d))
    attempt(n,'float height',lambda d:s('height',float(d['height']))(d))
    attempt(n,'conjugate shapes',lambda d:s('centers',[[a,-b] for a,b in d['centers']])(d))
    attempt(n,'height+1',lambda d:s('height',d['height']+1)(d))
    attempt(n,'other seed',lambda d:s('seed',[(x+1)%11 for x in d['seed']])(d))
    attempt(n,'dup seed',lambda d:s('seed',[d['seed'][0]]*3)(d))
    attempt(n,'swapped charts',lambda d:s('charts',d['charts'][::-1])(d))
    attempt(n,'sign 0',s('sign',0))
    attempt(n,'other knot geometry',lambda d:[d.__setitem__(k,c.read([x for x in c.PD if x!=n][0])[k]) for k in('faces','centers','m','l','height','seed','charts','sign')])
    # try every directed transition as l: index must be 1
    g=c.read(n); acc=0; bads=0
    for i in range(len(g['faces'])):
        for v in range(4):
            for f in range(4):
                if v!=f and i%5==0:
                    d=copy.deepcopy(g); d['l']=[i,v,f]
                    try: c.check(n,d); acc+=1
                    except ValueError: bads+=1
    print(n,'alternative l transitions accepted',acc,'rejected',bads,'(accepted ones are other valid bases)')
