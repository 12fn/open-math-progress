"""Exact checks for the nine-cycle. Python 3, no packages."""
from functools import cache
from itertools import product, combinations
from math import prod
from pathlib import Path
import re
import records

if not __debug__:
    raise RuntimeError("Use assertion-enabled Python")

SITES = tuple(range(9))
EDGES = [(i, (i+1) % 9) for i in SITES]
BITS = tuple(product(range(2), repeat=9))
T = {b: (-1)**sum(b[i]*b[j] for i,j in EDGES) for b in BITS}


def cuts():
    # proof.md is the certificate, read the cuts directly from its table.
    table = re.findall(r'^\|([1-8]{4})\|([IXYZ]{9})\|([IXYZ]{9})\|$',
                       Path("proof.md").read_text(), re.M)
    assert len(table) == len(set(a for a,p,q in table))
    assert {a for a,p,q in table} == set(
        '1358 1368 1458 1468 1367 1467 1457 1357 1356 1346 1347 1246 1247 1256 1257'.split())
    for a,p,q in table:
        A = tuple(map(int, a))
        B = tuple(i for i in SITES[1:] if i not in A)
        assert len(set(A)) == len(B) == 4
        yield A,B,p,q


@cache
def full(A):
    B = tuple(i for i in SITES if i not in A)
    rows = []
    for a in product(range(2), repeat=4):
        row = []
        for b in product(range(2), repeat=5):
            m = dict(zip(A+B, a+b))
            row.append(T[tuple(m[i] for i in SITES)])
        assert sum(x*x for x in row) == 32
        assert all(sum(x*y for x,y in zip(row,r)) == 0 for r in rows)
        rows.append(row)
    return True


@cache
def action(w):
    # For a basis input, each Y flips the bit and gives i*(-1)^bit.
    assert w.count('Y') % 2 == 0
    for b in BITS:
        out = tuple(x ^ (p in 'XY') for x,p in zip(b,w))
        neg = sum(x for x,p in zip(b,w) if p in 'ZY') + w.count('Y')//2
        assert T[b] * (-1)**neg == T[out], (w,b)
    return True


def conflict(p,q):
    return {i for i in SITES if 'I' not in (p[i],q[i]) and p[i] != q[i]}


def check_table():
    words = set()
    paired = set()
    for A,B,p,q in cuts():
        assert p[0] == q[0] != 'I'
        for D,w in ((A,p),(B,q)):
            assert all(i == 0 or i in D or w[i]=='I' for i in SITES)
            assert any(w[i]!='I' for i in D)
            assert full(D) and action(w)
            words.add(w)
        paired.update([(p,q),(q,p)])
    for w in ('ZXZIIIIII','ZIIIIIIZX','IIIIIZXZI','IIZXZIIII'):
        assert action(w)
    assert ('YYIXIXIXI','YIXIXIXIY') in paired
    # Check the hypotheses used to force a light side under k=q+2.
    def clashes(w):
        return set().union(*(conflict(w,v) for v in words if v[0] == w[0]))
    light = {p for p,q in paired if clashes(p) and clashes(q)}
    assert {'XIXIXZIIZ','XZIIZXIXI','ZXIXZIIII','ZIIIIZXIX'} <= light
    for p in ('XIXIXZIIZ','XZIIZXIXI','ZXIXIXZII','ZIIZXIXIX'):
        assert len(clashes(p)) >= 3
        assert len(set().union(*(conflict(p,v) for v in light if v[0]==p[0]))) >= 2
    assert conflict('XIXIXZIIZ','XZIIZXIXI') == {4,5}
    assert conflict('ZXIXIXZII','ZIIZXIXIX') == {3,6}
    assert ('ZXIXIXZII','ZIIIIIIZX') in paired
    assert ('ZIIZXIXIX','ZXZIIIIII') in paired
    print('All 15 paired cuts at site 0, including the conflict data, verified.')


def upper():
    # For each fixed cover, every edge contributes a constant or a unary sign.
    terms = []
    for correction,cover in [(False,(1,3,5,7)), (True,(2,4,6))]:
        for z in product(range(2), repeat=len(cover)):
            fixed = dict(zip(cover,z))
            c = 1
            if correction:
                fixed.update({0:1, 8:1})
                c = -2
            v = [[int(fixed.get(i,b)==b) for b in range(2)] for i in SITES]
            for i,j in EDGES[:-1]:
                if i not in fixed:
                    i,j = j,i
                v[j][1] *= (-1)**fixed[i]
            terms.append((c,v))
    assert len(terms)==24
    code = {(1,0): '0', (0,1): '1', (1,1): '+', (1,-1): '-'}
    records.check('upper', [str(c)+' '+''.join(code[tuple(f)] for f in v) for c,v in terms])
    for b in BITS:
        assert sum(c*prod(f[x] for f,x in zip(v,b)) for c,v in terms) == T[b]
    print('24 products verified at all 512 coordinates.')


def check_swap():
    # 0 is Z+, 2 and 7 are fixed bits, 1 and 8 the associated X bits.
    # Expand inner pairs in X,Z eigenbases. A bit here denotes the - ray if 1.
    for a,b in product(range(2),repeat=2):
        nz = set()
        for x,w,y,z in product(range(2),repeat=4):
            h = sum(T[0,i,a,j,w,z,k,b,l] * (-1)**(a*i + x*j + y*k + b*l)
                    for i,j,k,l in product(range(2),repeat=4))
            assert abs(h) == (16 if x^w==a and y^z==b else 0)
            if h:
                nz.add((x,w,y,z))
        for p in (0,1):
            for q in (2,3):
                for u,v in product(range(2),repeat=2):
                    assert sum(r[p]==u and r[q]==v for r in nz)==1
    print("Z case: each of 64 choices of signs and fixed inner rays has a unique contribution.")


def coordinates():
    """Tie both search coordinate systems to the raw tensor and Pauli table."""
    import supports as X
    import zsupports as Z

    sides = {}
    for A,B,p,q in cuts():
        sides[A] = p
        sides[B] = q
    for letter,sets in [('X', X.cuts),('Z',[tuple(i+1 for i in A) for A in Z.cuts])]:
        assert len(sets) == len(set(sets)) == 7
        pairs = {frozenset((A,B)) for A,B,p,q in cuts() if p[0]==letter}
        assert {frozenset((A,tuple(i for i in range(1,9) if i not in A))) for A in sets} == pairs

    # Z positive. Expand in the axes of (4), with unnormalized X rays.
    axes = 'ZXZXZZXZX'
    for A,active,_ in Z.checks:
        word = ''.join(t if not i or str(i) in active else 'I' for i,t in enumerate(axes))
        assert word == sides[tuple(map(int,A))]
    assert len(set(Z.codes)) == len(Z.codes) == 16
    for t in product(range(2),repeat=8):
        b,i,x,u,v,y,j,c = t
        val = sum(T[0,p,i,q,u,v,r,j,s]*(-1)**(p*b+q*x+r*y+s*c)
                  for p,q,r,s in product(range(2),repeat=4))
        assert val == (16*(-1)**(u*v) if t in Z.codes else 0)
    for a,b in product(range(2),repeat=2):
        block = {(x^a,u,y^b,v): (-1)**(u*v)
                 for i,_,x,u,v,y,_,j in Z.codes if i==a and j==b}
        assert block == {(x,x,y,y): (-1)**(x*y) for x,y in product(range(2),repeat=2)}

    # X positive. Use the joint XZ, ZX basis on 4,5 and computational
    # bits at 1,3,6,8. Independently check the overlap support in §7.
    seen = set()
    for a,i,u,p,q,v,j,b in product(range(2),repeat=8):
        val = sum(T[l,a,m,u,h,k,v,n,b]*(-1)**(m*i+n*j+p*h+h*k+q*k)
                  for l,m,h,k,n in product(range(2),repeat=5))
        assert val == (32 if a==b and p==u==i^a and q==v==j^a else 0)
        if val:
            seen.add((a,i,u,p,q,v,j,b))
    assert len(seen)==8
    # The last X case contracts two Y rays. Use pairs of integers for i^power.
    for i,t,y,z in product(range(2),repeat=4):
        support = set()
        for a,u,v,b in product(range(2),repeat=4):
            re,im = 0,0
            for l,m,n,h,k in product(range(2),repeat=5):
                val = T[l,a,m,u,n,v,h,k,b]*(-1)**(m*i+n*t+h*y+k*z)
                if h+k==1:
                    im += val
                else:
                    re += val*(-1)**h
            if (re,im)!=(0,0):
                support.add((a,u,v,b))
        expected = {(s,s^i,s^i^t,s) for s in (0,1)}
        assert not support or support==expected
    print("X and Z coordinates, all paired search cuts and two-Y contractions verified.")


if __name__ == '__main__':
    check_table()
    upper()
    check_swap()
    coordinates()
