#!/usr/bin/env python3
"""Independent replay. Construct a strict tetrahedron for every individual labeling."""
import sys
from itertools import product


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y*w-z*v, z*u-x*w, x*v-y*u)


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]


def add3(a, b, c):
    return (a[0]+b[0]+c[0], a[1]+b[1]+c[1], a[2]+b[2]+c[2])


def scale(s, v):
    return (s*v[0], s*v[1], s*v[2])


def plane(triple, labels, P):
    # Solve n.p = K +/- 1 for each of three points by reciprocal vectors.
    i, j, k = triple
    u, v, w = P[i], P[j], P[k]
    x, y, z = cross(v,w), cross(w,u), cross(u,v)
    d = dot(u,x)
    if d == 0:
        raise ValueError("no reciprocal basis")
    K = 10**9
    t = 1 if d > 0 else -1
    n = add3(*(scale(t*(K+e), h) for e,h in zip(labels,(x,y,z))))
    b = K*abs(d)
    values = [dot(p,n)-b for p in P]
    if 0 in values:
        raise ValueError("boundary point")
    outside = sum(1<<i for i in range(16) if values[i] > 0)
    return n, b, outside


def vertices(faces):
    # Intersect each set of three planes in a unique finite vertex
    # and test its slack in the fourth inequality by integer arithmetic.
    for i in range(4):
        (n,h,_),(a,r,_),(b,s,_),(c,t,_) = faces[i:] + faces[:i]
        u = cross(b,c)
        denom = dot(a,u)
        vertex = add3(scale(r,u), scale(s,cross(c,a)), scale(t,cross(a,b)))
        if (h*denom-dot(n,vertex))*denom <= 0:
            raise ValueError("singular vertex or nonpositive slack")


def replay(path):
    with open(path, encoding='ascii') as f:
        P = [tuple(int(v) for v in next(f).split()) for _ in range(16)]
        rows = [s.split() for s in f]
    if len(rows) != 16 or len(set(P)) != 16 or any(len(p)!=3 for p in P):
        raise ValueError("bad data")
    reached = bytearray(65536)
    for line in rows:
        mask, a, b, c, d = line
        free = [int(v,16) for v in a+b+c+d]
        if len(mask)!=16 or set(mask)-set('.+-') or sorted(free)!=[i for i in range(16) if mask[i]=='.']:
            raise ValueError("bad template")
        tables = []
        for face in (a,b,c,d):
            indices = [int(v,16) for v in face]
            block = []
            for signs in product((-1,1), repeat=3):
                extra = sum(1<<j for j,s in zip(indices,signs) if s>0)
                block.append((extra,plane(indices,signs,P)))
            tables.append(block)
        fixed = sum(1<<i for i,label in enumerate(mask) if label=='-')
        for choice in product(*tables):
            expected = fixed
            actual = 0
            faces = []
            for extra,f in choice:
                expected |= extra
                actual |= f[2]
                faces.append(f)
            if expected != actual:
                raise ValueError(f"incorrect classification for {expected}")
            vertices(faces)
            reached[actual] = 1
    if not all(reached):
        raise ValueError("missing labeling")
    print("PASS: 65536 strict labelings, all four rational vertices verified in each case.")


if __name__ == '__main__':
    try:
        replay(sys.argv[1] if len(sys.argv)>1 else 'certificate.txt')
    except (OSError, StopIteration, ValueError) as e:
        sys.exit('REJECT: '+str(e))
