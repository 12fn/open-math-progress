"""Generate a split tree for the optional Poisson relaxation (stdlib).

Usage: python3 -B boxes.py 4 0.72 four.tree
The independent checker supplies the numerical proof for four slots.
"""
from functools import lru_cache
from math import factorial
from fractions import Fraction as F
import sys

Q = 1 << 30
M = 16
R = 1024
K = int(sys.argv[1])
threshold = F(sys.argv[2])
b = threshold.denominator
a = threshold.numerator

zero = (Q,) + (0,)*K
@lru_cache(16000)
def mul(p, r, hi):
    w = [0]*(K+1)
    for i,s in enumerate(p):
        if s:
            for j,t in enumerate(r):
                w[min(i+j,K)] += s*t
    w = [x//Q for x in w]
    w[K if hi else 0] += sum(p)-sum(w)
    return tuple(w)


@lru_cache(64000)
def factor(x, hi):
    if not x:
        return zero
    # Prove brackets on exp(-x/R) from exp(-1/R).
    # Taylor up to degree 6 alternating, then repeated squaring.
    v = F(1,R)
    s = sum((-v)**i / factorial(i) for i in range(7))
    lo,up = s-v**7/factorial(7), s
    D = Q*Q
    ll,uu = int(lo*D), int(up*D)+1
    y,z = D,D
    j=x
    while j:
        if j&1:
            y,z = y*ll//D, (z*uu+D-1)//D
        ll,uu = ll*ll//D,(uu*uu+D-1)//D
        j//=2
    prob = []
    for i in range(K):
        prob.append((y if hi else z+Q-1)//Q)
        y,z = y*x//(R*(i+1)), (z*x+R*(i+1)-1)//(R*(i+1))
    if not hi and sum(prob)>Q:
        for i in range(K-1,-1,-1):
            prob[i] = max(0,prob[i]-(sum(prob)-Q))
    return tuple(prob+[Q-sum(prob)])


@lru_cache(64000)
def endpoint(v,hi):
    f=[0]
    for i in range(K):
        x=v[min(i,len(v)-1)]
        z=0 if x==M*R else sum(factor(x,hi)[:i+1])
        f.append(max(f[-1],z))
    f.append(Q)
    return tuple(t-u for t,u in zip(f[1:],f))


@lru_cache(64000)
def ends(box):
    return endpoint(box[0], False),endpoint(box[1],True)


def mean(v):
    return sum(i*t for i,t in enumerate(v))


@lru_cache(32000)
def width(box):
    lo,hi = ends(box)
    return mean(hi)-mean(lo)


@lru_cache(16000)
def bisect(box):
    l,u=box
    opts=[]
    for j,(x,y) in enumerate(zip(l,u)):
        if y-x<=1:continue
        t=(x+y)//2
        opts.append((j, ((l,u[:j]+tuple(min(t,z) for z in u[j:])),
                     (tuple(max(t,z) for z in l[:j+1])+l[j+1:],u))))
    return opts


def cert(boxes):
    # On the two copies, obtain survival brackets and upper layer prices.
    alive1=alive2=whole=zero
    d=[]
    run=[]
    for j,box in enumerate(boxes,1):
        p,r=ends(box)
        whole=mul(whole,r,True)
        d.append(mean(whole))
        alive1 = mul(alive1,p,False)
        alive2 = mul(alive2,r,True)
        run.append((sum(alive1[j:]), sum(alive2[j:])))
        # Drop dead mass so that failed paths never revive.
        alive1 = (0,)*j+alive1[j:]
        alive2 = (0,)*j+alive2[j:]
    d.append(K*Q)
    y=(b*Q - a*(Q+d[0]))*Q
    for j,(lo,hi) in enumerate(run):
        c=b*Q-a*(d[j+1]-d[j])
        y+=c*(lo if c>0 else hi)
    return y


def solve():
    boxes = [((0,)*j,(M*R,)*j) for j in reversed(range(1,K))]
    stack=[boxes]
    codes = bytearray()
    while stack:
        boxes = stack.pop()
        if cert(boxes) >= 0:
            codes.append(ord('0'))
            continue
        opts = []
        offset = 1
        for j in range(K-1):
            for i, ab in bisect(boxes[j]):
                kids = [boxes[:j]+[u]+boxes[j+1:] for u in ab]
                v = [min(0,cert(kid)) for kid in kids]
                # Prioritize improvement in the bound with some weight
                # on the contraction of the stochastic envelope.
                gain = 2*width(boxes[j])-sum(map(width,ab))
                opts.append((sum(v) + gain*b*Q//30, min(v), kids, offset+i))
            offset += K-1-j
        if not opts:
            raise ValueError(("unresolved box at current resolution",boxes))
        _,_,kids,code = max(opts,key=lambda kv:kv[:2])
        codes.append(ord('0')+code)
        stack.extend(reversed(kids))
    print("covered", K, threshold, len(codes))
    if len(sys.argv)>3:
        if len(codes)>4800000 or K>4:
            raise ValueError("only small trees supported for export")
        with open(sys.argv[3], 'wb') as f:
            for i in range(0,len(codes),100):
                f.write(codes[i:i+100]+b'\n')


if __name__ == '__main__':
    if K<2 or threshold<0:
        raise ValueError("expected at least two slots and a nonnegative threshold")
    solve()
