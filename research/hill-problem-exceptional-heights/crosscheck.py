"""Redundancy checks, separate from the root count."""
from models import *
from tail import fit

def common(a,b):
    assert max(a.l,b.l)<=min(a.h,b.h),(a,b)

def band():
    F=interpolate(1)[2]
    with open('base/base/base/samples.txt') as data:
        for node in range(829,872,6):
            n,*z=map(int,data.readline().split())
            assert n==node and len(z)==32
            h=box(Q(n,2000))
            k=h.div(2).root()
            # epsilon=h k, x=16 epsilon - 3
            x=h*k*16-O*3
            assert x.norm()<=S
            for i,row in enumerate(F):
                for j,a in enumerate(row):
                    r=4*i+j
                    # Undo the lower scaling by k.
                    e=int(j>=2)-int(i>=2)
                    f={-1:k.inv(),0:O,1:k}[e]
                    y=a.value(x)*f
                    d=a.diff().value(x)*k*24*f+(y*h.inv()*e).div(2)
                    for l,b in [(r,y),(16+r,d)]:
                        common(b,B((z[l]-1)*S//10**19,up((z[l]+1)*S,10**19)))
    print('PASS 256 overlaps with base transfer values and height derivatives')

def symplectic():
    cnt=0
    for i,slab in enumerate(rows()):
        for (m,k,x),f in zip(slab,read(i),strict=True):
            cnt+=1
            for p in range(4):
                for q in range(p+1,4):
                    s=sum((f[p+u]*f[q+u+8]-f[p+u+8]*f[q+u] for u in (0,4)),Z)
                    common(s,box((x if m else 1)*int(q==p+2)))
    print('PASS conformal symplectic identity at',cnt,'samples')

def joins():
    prev=None
    for i,(m,l,h,n,_) in enumerate(slabs()):
        F=interpolate(i)[2]
        def at(x):
            a=[]
            for order in range(4):
                for row in F:
                    for v in row:
                        for _ in range(order):v=v.diff()
                        a.append(v.value(x)*box((2/(h-l))**order))
            return a
        if i:
            b=at(O if m else -O)
            for j in range(16 if i==5 else 64):common(prev[j],b[j])
        prev=at(-O if m else O)
    print('PASS 30 joins including chart switch')

def leading():
    # Machin formula, consecutive alternating series.
    def arc(d):
        a=sum(Q((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(72))
        return B(-bound(-a),bound(a+Q(1,145*d**145)))
    pi=arc(5)*16-arc(239)*4
    a=[O*4,O*2,O,O*2]
    b=[O*4-pi*3,O*(-2),O*(-2),O*4-(pi*3).div(2)]
    c=fit(read(31),45,3)
    for x,y in zip(c[0,0],(a+b)*2,strict=True):common(x,y)
    for x,y in zip(c[1,1],([-z for z in b]+a)*2,strict=True):common(x,y.div(64))
    print('PASS all constant and leading logarithmic coefficients')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    symplectic()
    band()
    joins()
    leading()
