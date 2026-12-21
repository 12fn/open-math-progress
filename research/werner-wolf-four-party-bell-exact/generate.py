"""Construct rational gap certificates. Not imported by any verifier."""
from explore import reduce_row, add, sub, mul, diff, val
from fractions import Fraction as F
from math import comb, lcm
import json
import sys

def bern(a,l,h):
    # Substitute r=l+(h-l)t, convert monomials to Bernstein
    n=len(a)-1
    c=[sum(v*comb(i,j)*l**(i-j)*(h-l)**j for i,v in enumerate(a) if i>=j)
       for j in range(n+1)]
    return [str(sum(c[j]*F(comb(i,j),comb(n,j)) for j in range(i+1))) for i in range(n+1)]

def rem(a,d):
    while len(a)>=len(d):
        a=sub(a,mul([0]*(len(a)-len(d))+[F(a[-1],d[-1])],d))[:-1]
    return a+[0]*(len(d)-1-len(a))

def relation(a,b,d):
    # Relation on the rational function a/b modulo d
    degree=len(d)-1
    basis={}
    for i in range(degree+1):
        u=[1]
        for k in range(degree): u=rem(mul(u,a if k<i else b),d)
        row=u+[int(k==i) for k in range(degree+1)]
        for j in range(degree):
            if row[j]:
                if j in basis:
                    row=[x-row[j]*y for x,y in zip(row,basis[j])]
                else:
                    basis[j]=[F(x,row[j]) for x in row]
                    break
        else:
            out=row[degree:degree+1+i]
            den=lcm(*(t.denominator for t in out))
            return [int(t*den) for t in out]
    raise ArithmeticError

data={}
for n,d,m,sg in zip([22,279,319,360],[[-5,-5,51,-45],[1,-6,3],[4,-17,-49,31,-5],[1,-3,-1,5]],
                          [-24636,18350,16489,37381],[-1,-1,1,1]):
    A,B,a,b=reduce_row(n)
    l,h=F(m-1,100000),F(m+1,100000)
    L,H=l,h
    for i in range(52):
        mid=(L+H)/2
        if val(d,mid)*val(d,H)>0:H=mid
        else:L=mid
    p=mul([sg],diff(a));q=mul([-sg],diff(b))
    t=add(p,q)
    core=add(mul(q,[a[2],2*a[3]]),mul(p,[b[2],2*b[3]]))
    slope=add(mul(q,[a[3]]),mul(p,[b[3]]))
    def residual(x):return bern(mul(t,[-1],add(core,mul([x],slope))),l,h)
    obj=relation(mul(a,t,t),mul([8],p,p),d)
    print(n,obj)
    dual={'left':residual(-1),'right':residual(F(1,2) if n==319 else F(1)),
          'square': q+[-v for v in p]}
    if n==319:
        g=mul(t,add(mul(q,a),mul(p,b)))
        dual.update(excess=bern(sub(g,mul([36],p,q)),l,h),
                    scale=bern(mul(p,q,[F(1,2)]),l,h),
                    tail=bern(sub([72],add(mul([6],a),mul([3],b))),F(1,2),F(1)))
    data[str(n)]={'8A':A,'8B':B,
                  'a':a,'b':b,'root':d,'box':list(map(str,[l,h])),'narrow':list(map(str,[L,H])),
                  'p':p,'q':q,'value2':obj,'prime':{22:7,279:7,319:17,360:3}[n], 'dual':dual}
result=json.dumps(data,indent=2)+'\n'
if sys.argv[1:]==['--check']:
    with open('certificates.json') as f:
        if f.read()!=result:
            raise RuntimeError('certificate regeneration mismatch')
    print('identical regeneration')
elif len(sys.argv)==1:
    with open('certificates.json','w') as f:
        f.write(result)
else:
    raise SystemExit('usage: python generate.py [--check]')
