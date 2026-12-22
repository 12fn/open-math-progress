"""Standalone verifier. The only nonstandard dependency is python-flint."""
import json
from pathlib import Path
from itertools import combinations
from flint import ctx, arb, acb, arb_mat, fmpq, fmpq_mat
from topology import count, replay, orbit, require, V

ROOT = Path(__file__).resolve().parent
def linear(T):
    # Angles measured in half turns. Slot j-1 is the pair containing 0j.
    n = count(T)
    m = 3*n
    rows = []
    seen = set()
    for i in range(n):
        rows.append([int(j//3==i) for j in range(m)]+[1])
        for a,b in combinations(V,2):
            if (i,(a,b)) in seen:
                continue
            E = orbit(T,i,[a,b])
            seen.update(E)
            row = [0]*m+[2]
            for k,(u,v) in E:
                row[3*k+(u^v)-1] += 1
            rows.append(row)
    require(len(rows)==2*n,'edge count')
    A = fmpq_mat(rows)
    R,r = A.rref()
    piv = [next(j for j in range(m) if R[i,j]) for i in range(r)]
    free = [j for j in range(m) if j not in piv]
    require(len(free)==n+1,'rank')
    b = fmpq_mat(m,1)
    B = fmpq_mat(m,len(free))
    for k,j in enumerate(free):
        B[j,k] = 1
    for i,j in enumerate(piv):
        b[j,0] = R[i,m]
        for k,l in enumerate(free):
            B[j,k] = -R[i,l]
    require(A * fmpq_mat([B.tolist()[j]+[b[j,0]] for j in range(m)]
                          +[[0]*len(free)+[-1]]) == fmpq_mat(2*n,len(free)+1),'linear constraints')
    return arb_mat(b),arb_mat(B),free

def col(xs):
    return arb_mat([[x] for x in xs])

def midpoint(A):
    return arb_mat([[x.mid() for x in row] for row in A.tolist()])

def lob(theta):
    return acb(0,2*theta).exp().polylog(2).imag/2

def geometry(T,angles):
    b,B,free = linear(T)
    d = len(free)
    pi = arb.pi()
    Bt = B.transpose()
    def theta(x):
        return ((b+B*x)*pi).entries()
    def gradient(x):
        return Bt*col([(2*t.sin()).log() for t in theta(x)])
    def jacobian(x):
        return Bt*arb_mat([[v*(pi*t.cot()) for v in row]
                           for t,row in zip(theta(x), B.tolist())])
    require(len(angles)==3*count(T) and all(type(a)==int for a in angles),'angle list')
    x = midpoint(col([arb(fmpq(angles[j],10**14)) for j in free]))
    require(all(abs(t/pi-arb(fmpq(a,10**14)))<arb('1e-10')
                for t,a in zip(theta(x),angles)),'inconsistent angles')
    # Two refinements. Success is verified below.
    x = midpoint(x-jacobian(x).inv()*gradient(x))
    x = midpoint(x-jacobian(x).inv()*gradient(x))
    radius = arb(2)**-100
    box = x + col([arb(0,radius) for _ in free])
    ts = theta(box)
    require(all(0<t and t<pi for t in ts),'nonpositive angle')
    A = midpoint(jacobian(x).inv())
    identity = arb_mat([[int(i==j) for j in range(d)] for i in range(d)])
    defect = identity - A*jacobian(box)
    require(all(sum(map(abs,row))<arb('0.5') for row in defect.tolist()),'derivative')
    require(all(abs(y)<radius/2 for y in (A*gradient(x)).entries()),'residual')
    return sum(map(lob,ts))

def constants():
    ctx.prec = 180
    pi = arb.pi()
    v = 3*lob(pi/3)
    loss = v-lob(2*pi/5)-2*lob(3*pi/10)
    require(0<loss and loss<v,'threshold')
    require(1014941606409<v*10**12<1014941606410,'v3 interval')
    require(17586915011<loss*10**12<17586915012,'loss interval')
    require(43967287528<5*loss*10**12/2<43967287529,'stronger interval')
    return v,loss

