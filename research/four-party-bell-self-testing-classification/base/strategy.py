"""Print the four local phases and GHZ phase for any table row.

This decimal replay is independent of the proof of the upper bounds.
Exact construction in proof.md. Uses no third-party dependencies.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction
import sys
from check import maps, read, tangents, parameter

def dec(x):
    if isinstance(x,Fraction):return D(x.numerator)/x.denominator
    return D(x)

def normalize(a,b):
    r=(a*a+b*b).sqrt()
    return a/r,b/r

def half(x):
    # cosine x and nonnegative sine at the doubled angle
    return ((1+x)/2).sqrt(),((1-x)/2).sqrt()

def vectors(n):
    if n in tangents():
        d,k,L=tangents()[n]
        def at(t):
            if not isinstance(t,tuple):return dec(t)
            a=D(0)
            for c in reversed(t):a=a*D(d).sqrt()+dec(c)
            return a
        return [normalize(D(1),D(k).sqrt()*at(t)) for t in L]
    l,h=parameter(n,240)
    y=dec((l+h)/2)
    if n in (1,59520):
        return [(y.sqrt(),(1-y).sqrt())]*5
    if n in (14,2177,4110):
        c,s=(1-y).sqrt(),y.sqrt()
        a,b,d={
            14:(c*(1+2*y),s*(4*y-3),c*(4*y-1)),
            2177:(-c*(1+2*y),-s*(3-2*y),c*(4*y-1)),
            4110:(c*(1+2*y),s*(4*y-3),c*(1+2*y))
        }[n]
        mid=(a+d)/2
        lam=mid+(1 if mid>=0 else -1)*(((a-d)/2)**2+b*b).sqrt()
        w=normalize(b,lam-a)
        return [(c,s),(c,s),w,w,(c,s)]
    if n==281:
        x=((1+y*y)/4).sqrt()
        z=(2*x*x-1)/x
        u,v=(1-x*x).sqrt(),(1-z*z).sqrt()
        w=normalize(-x-u*v,v-u*z)
        return [half(x),half(x),half(z),half(z),w]
    assert n==1102
    w=normalize((y*y-2*y-1)/2,2*(1-y*y).sqrt())
    return [half(y),w,half(-y),half(-y),half(y)]

def transport(n,changes):
    seed,p,a,k,_=changes.get(n,(n,range(5),0,0,0))
    w=vectors(seed)
    v=[None]*5
    for i,j in enumerate(p):
        t=(a>>i)&1
        v[j]=(w[i][t],(-1)**((k>>j)&1)*w[i][1-t])
    return v

def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c

def walsh(n,z):
    # Original two nested sums with 0-based binary indices.
    real=imag=D(0)
    for s in range(16):
        b=sum((-1)**(((n>>u)&1)+(s&u).bit_count()) for u in range(16))
        t=(D(b)/16,D(0))
        for i in range(4):
            if (s>>i)&1:t=mul(t,z[i])
        real+=t[0]
        imag+=t[1]
    return real,imag

def replay(n,center,g,changes):
    v=transport(n,changes)
    z=[mul(w,w) for w in v[:4]]
    a,b=walsh(n,z)
    t=a*a+b*b
    m=t.sqrt()
    tau=a/m,b/m
    assert abs(m-D(center))<D('5e-13')
    assert abs(sum(D(x)*t**i for i,x in enumerate(g)))<D('1e-58')
    assert all(abs(r*r+s*s-1)<D('1e-65') for r,s in z+[tau])
    # The fifth vector agrees with the projected phase up to overall sign.
    x,y=v[4]
    for w in v[:4]:x,y=mul((x,y),w)
    assert abs(x*b-y*a)<D('1e-65')
    return m,z,tau

def show(q):
    a,b=q
    return f'({a:.30f}, {b:.30f})'

def main():
    selected=set(map(int,sys.argv[1:]))
    changes=maps()
    done=set()
    with localcontext() as ctx:
        ctx.prec=76
        for center,g,groups in read('table.json'):
            for n in sorted(sum(groups.values(),[])):
                if selected and n not in selected:continue
                m,z,tau=replay(n,center,g,changes)
                print(f'{n:4}   {m:.30f}')
                if selected:
                    for i,x in enumerate(z): print(f'  z{i}   {show(x)}')
                    print('  tau ',show(tau))
                done.add(n)
    if selected-done:sys.exit('Unknown row(s) '+str(sorted(selected-done)))
    print('Replayed',len(done),'row(s) in the original Walsh formula.')

if __name__=='__main__':main()
