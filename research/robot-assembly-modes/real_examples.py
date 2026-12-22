"""Generate all-real witnesses and certify by exact integer inequalities.

Generator uses Decimal. Only check() and the list of integer data are trusted.
Each tuple in DATA is 10^6 times the corresponding pin displacement.
"""
from decimal import Decimal as D, localcontext
from math import prod

DATA = {
    3: [(999990, 0), (-499995, 866017), (-499995, -866017)],
    4: [(999950, -150), (-100, 999900), (-999850, 0), (0, -999750)],
    5: [(999990, 0), (309014, 951047), (-809009, 587779),
        (-809009, -587779), (309014, -951047)],
    6: [(999990, 0), (939683, 342017), (-499995, 866017),
        (-766037, 642781), (-499995, -866017), (-173646, -984798)],
    7: [(999990, 0), (623484, 781824), (-222519, 974918), (-900960, 433879),
        (-900960, -433879), (-222519, -974918), (623484, -781824)],
    8: [(999990, 0), (994512, 104527), (207910, 978138), (-499995, 866017),
        (-866017, 499995), (-743137, -669124), (-499995, -866017), (406732, -913536)]
}
SCALE = 10**260

def check(n,centers):
    # All conditions use only integers. Scale variables by SCALE,
    # squared lengths by SCALE**2. See WITNESSES.md for proof.
    assert type(n) is int and 3<=n<=8
    assert len(centers)==2**(n+1)-4 and len(DATA[n])==n
    assert all(type(c) is int for row in DATA[n] for c in row)
    assert all(sum(col)==0 for col in zip(*DATA[n]))
    assert all(0 < x*x+y*y < 10**12 for x,y in DATA[n])
    K = SCALE
    distances = []
    low = None
    worst = 0
    for points in centers:
        assert len(points)==n and all(type(c) is int for row in points for c in row)
        diag,off = 1,1
        for i,(x,y) in enumerate(points):
            assert abs(x)<2*K and abs(y)<2*K
            X,Y = points[(i+1)%n]
            a,b = DATA[n][i]
            a,b = a*(K//10**6),b*(K//10**6)
            dx,dy = a+x-X,b+y-Y
            target = a*a+b*b+K*K//(10**32 if i==0 else 10**42)
            worst = max(worst,abs(x*x+y*y-K*K),abs(dx*dx+dy*dy-target))
            diag *= x*dy-y*dx
            off *= X*dy-Y*dx
            if i==0:
                distances.append((a+x)**2+(b+y)**2)
        numerator = 4**n*abs(diag-off)
        low = min(low,numerator) if low is not None else numerator
    distances.sort()
    gap = min(y-x for x,y in zip(distances,distances[1:]))
    assert worst*10**245 < K*K
    assert low*10**80 > K**(2*n)
    assert gap*10**125 > K*K
    print(n,len(centers),'PASS',flush=True)

# Untrusted numerical generator. Operations on pairs are complex arithmetic.
def mul(x,y):
    a,b = x
    c,d = y
    return a*c-b*d,a*d+b*c

def add(x,y):
    return x[0]+y[0],x[1]+y[1]

def conj(x):
    return x[0],-x[1]

def norm(x):
    return x[0]*x[0]+x[1]*x[1]

def divide(x,y):
    a,b = mul(x,conj(y))
    m = norm(y)
    return a/m,b/m

def rotate(z,h):
    a,b = mul(z,(1,h))
    m = (a*a+b*b).sqrt()
    return a/m,b/m

def cross(z,w):
    return z[0]*w[1]-z[1]*w[0]

def seeds(d,eps):
    n = len(d)
    for mask in range(1,1<<n):
        if mask.bit_count()<2:
            continue
        u,v = (D(1),D(0)),(D(0),D(0))
        for i,a in enumerate(d):
            if mask>>i&1:
                u,v = add(u,mul(a,conj(v))),add(v,mul(a,conj(u)))
        h = (norm(v)-u[1]**2).sqrt()
        for sign in [-1,1]:
            z = divide((sign*h,u[1]),conj(v))
            orbit = []
            for i,a in enumerate(d):
                orbit.append(z)
                if mask>>i&1:
                    z = divide(add(z,a),add((D(1),D(0)),mul(conj(a),z)))
            yield orbit
    # Roots in (8) near the directions d_j, j>0, and their negatives.
    for a in d[1:]:
        q = D(0)
        for _ in range(7):
            factors = [cross(b,mul(a,(1,q))) for b in d]
            derivs = [cross(b,mul(a,(0,1))) for b in d]
            f,g = D(0),D(0)
            for i in range(n):
                u,v = eps[i],D(0)
                for j in range(n):
                    if j!=i:
                        u,v = u*factors[j],v*factors[j]+u*derivs[j]
                f += u
                g += v
            q -= f/g
        for sign in [-1,1]:
            z = rotate((sign*a[0],sign*a[1]),q)
            orbit = [z]
            h = D(0)
            for i in range(n-1):
                h -= eps[i]/(2*cross(z,d[i]))
                orbit.append(rotate(z,h))
            yield orbit

def refine(d,eps,points):
    n = len(d)
    for _ in range(10):
        # Solve the cyclic bidiagonal Newton system in tangent coordinates.
        slope,offset = [D(1)],[D(0)]
        worst = 0
        for i,z in enumerate(points):
            w = points[(i+1)%n]
            edge = d[i][0]+z[0]-w[0],d[i][1]+z[1]-w[1]
            residual = norm(edge)-norm(d[i])-eps[i]
            worst = max(worst,abs(residual))
            a,b = 2*cross(z,edge),2*cross(w,edge)
            slope.append(a*slope[-1]/b)
            offset.append((a*offset[-1]+residual)/b)
        if worst<D('1e-266'):
            break
        h = offset[-1]/(1-slope[-1])
        points = [rotate(z,slope[i]*h+offset[i]) for i,z in enumerate(points)]
    return [(int(x*SCALE),int(y*SCALE)) for x,y in points]

def generate(n):
    with localcontext() as ctx:
        ctx.prec = 350
        d = [(D(x)/10**6,D(y)/10**6) for x,y in DATA[n]]
        eps = [D('1e-32')]+[D('1e-42')]*(n-1)
        return [refine(d,eps,orbit) for orbit in seeds(d,eps)]

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('n certified real solutions with distinct s')
    for n in DATA:
        check(n,generate(n))
