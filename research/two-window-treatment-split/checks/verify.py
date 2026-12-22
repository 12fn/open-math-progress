"""Exact residual verifier. Standard library only. Does not import the generator."""
import json
import os
import sys
from fractions import Fraction as F

# Centers for (G, G') in units of 10^-10, tolerance one such unit.
EXPECTED = {
    "0":         (5968665269, -3939783411),
    "0.5":       (5069160310,      837826),
    "1":         (5969805362,  3943506620),
    "0.4998720": (5069160257,        -210),
    "0.4998721": (5069160257,         445),
}
Q = 10**36
EPS = F(1,10**26)

def require(test, why):
    if not test:
        raise ValueError(why)

def distinct(items):
    require(len(dict(items)) == len(items), "duplicate key")
    return dict(items)

# Polynomials in the unit local coordinate, ascending powers.
def add(*terms):
    c = [0]*max(map(len, terms))
    for t in terms:
        for i,v in enumerate(t):
            c[i] += v
    return c

def mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            out[i+j] += v*w
    return out

def scale(s,a):
    return [s*v for v in a]

def norm(p):
    return sum(map(abs,p))

def check_piece(raw, start, x, k):
    require(type(raw) is list and len(raw)==4, "piece shape")
    for p in raw:
        require(type(p) is list and len(p)==27 and all(type(v) is int for v in p),
                "coefficient format")
    require([p[0] for p in raw] == start, "initial value or continuity")
    require(all(norm(p) <= Q*limit for p,limit in zip(raw,(3,3,8,8))), "box")
    n1,n2,z1,z2 = [[F(v,Q) for v in p] for p in raw]
    rate, drate = [(2*x,2), (0,0), (2-2*x,-2)][k//8]
    elapsed = [F(k%8,16), F(1,16)]
    space = add([1], scale(F(-1,100),add(n1,n2)))
    dspace = scale(F(-1,100),add(z1,z2))
    for n,other,z,dother,r,alpha,beta in [
            (n1,n2,z1,z2,F(1,100),F(1,2),F(1,1000)),
            (n2,n1,z2,z1,F(1,50),3,F(1,500))]:
        loss = add([alpha*rate],scale(2*beta*rate**2,elapsed))
        dloss = scale(drate,add([alpha],scale(4*beta*rate,elapsed)))
        percap = add(scale(r,space),scale(-1,loss),[F(-4,5)])
        dpercap = add(scale(r,dspace),scale(-1,dloss))
        rhs = add(mul(percap,n),scale(F(4,5),other))
        drhs = add(mul(percap,z),mul(dpercap,n),scale(F(4,5),dother))
        for p,f in [(n,rhs),(z,drhs)]:
            minus_dt = [-16*i*p[i] for i in range(1,len(p))]
            require(norm(add(f,minus_dt)) <= EPS, f"residual at x={x}, piece {k}")
    return list(map(sum,raw))

def verify(data):
    require(type(data) is dict and data.keys()==EXPECTED.keys(), "schedule set")
    # exp(24) < 3^24. Two components contribute to each observable.
    err = 2*F(3,2)*3**24*EPS
    require(err < F(1,10**14), "propagation error")
    for key,centers in EXPECTED.items():
        pieces = data[key]
        require(type(pieces) is list and len(pieces)==24, "piece count")
        state = [Q,Q,0,0]
        for k,piece in enumerate(pieces):
            state = check_piece(piece,state,F(key),k)
        for a,b,c in [(0,1,centers[0]),(2,3,centers[1])]:
            require(abs(F(state[a]+state[b],Q)-F(c,10**10))+err < F(1,10**10),
                    f"terminal interval at x={key}")
        print(key, *centers, "OK (units 1e-10, radius 1)")
    require(EXPECTED["0.5"][0]+2 < min(EXPECTED[v][0] for v in ("0","1")), "gap")
    require(EXPECTED["0.4998720"][1] < -1 and EXPECTED["0.4998721"][1] > 1, "signs")

if __name__ == '__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificate.json')) as file:
        verify(json.load(file,object_pairs_hook=distinct))
