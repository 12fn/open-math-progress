"""Arb verification of every support inequality used by enumerate.cpp and of a stronger charge.
A certificate line is: (Y5-Y7) r Y7 b,c b,c ...   in units 1e-7; r = occurrences of the
degree-seven edge outside the table; (0,b,c) = sorted weight triples of the tetrahedra."""
import sys, itertools, lzma
from functools import lru_cache
from flint import arb, acb, fmpq, ctx
ctx.prec=100
PI=arb.pi(); R=PI/3; U=10**7
def lob(t): return acb(t.cos()**2-t.sin()**2,2*t.sin()*t.cos()).polylog(2).imag/2
V3=3*lob(R)
@lru_cache(None)
def K(b,c):                                   # exact supremum at the critical point
    if c==0: return arb(0)
    w=[arb(fmpq(x,U)) for x in (0,b,c)]; s=[x.exp() for x in w]
    assert s[0]+s[1]>s[2], 'triangle'
    v=-V3
    for i in range(3):
        d,e=s[i-1],s[i-2]; t=((d*d+e*e-s[i]*s[i])/(2*d*e)).acos(); v+=lob(t)+w[i]*(t-R)
    return v
def Ks(w): w=sorted(w); return K(w[1]-w[0],w[2]-w[0])
@lru_cache(None)
def outside(y): return [Ks([y*i for i in h])/sum(h) for h in itertools.product(range(3),repeat=3) if sum(h)]
def charge(p=402000,q=599000,a='0.00453',b='0.00411'):
    a,b=arb(a),arb(b); ch=[(i,j) for i in range(3) for j in range(3-i)]
    for row in itertools.product(ch,repeat=3):
        assert Ks([p*i-q*j for i,j in row])<=a*sum(i for i,_ in row)+b*sum(j for _,j in row) or not any(map(any,row)),row
    return arb(fmpq(p+q,U))*R-5*a-7*b
def main():
    print('v3',V3.str(20),' charge per unit S',charge().str(12))
    for spec in sys.argv[1:]:
        f,t=spec.split(':'); T=arb(t); n=0; weak=None
        for l in (lzma.open(f,'rt') if f.endswith('.xz') else open(f)):
            x=l.split(); d,r,y=map(int,x[:3]); v=arb(fmpq(d,U))*R
            for z in x[3:]: v-=K(*map(int,z.split(',')))
            if r:
                for o in outside(y): assert v-r*o>T,l
                assert v>T,l
            else: assert v>T,l
            n+=1
        print(f,'all',n,'inequalities strictly above',t,flush=True)
    print('distinct costs',K.cache_info().currsize)
if __name__=='__main__': main()
