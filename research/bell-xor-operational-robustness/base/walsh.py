"""Separate exact check in the original five-angle Walsh coordinates.

Use a single supplied maximizing strategy for each row. Work modulo the
parameter polynomial f. A pair (A,B) represents A + i sqrt(r) B.
"""
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, 'base')
from univar import P, X, common
from values import pairs, other
import check as base

if not __debug__:
    raise RuntimeError("assertions required")


def param(n, g):
    """Return f, r, squared value numerator/denominator and lines (a, sqrt(r)*b)."""
    if n in base.tangents():
        D, k, w = base.tangents()[n]
        return X**2-D, P(k), P(-g[0]), P(g[1]), [(P(1),P(z)) for z in w]
    y = X
    if n in pairs():
        f, U, V = pairs()[n]
        u, v = U.der(), V.der()
        # Generate the pair matrix directly by contraction of the triple.
        # a=c*A, b=s*B, d=c*D with c^2=1-y and s^2=y.
        S = base.reduced(n, [(0,1,4), (2,3)])
        A, D = [S[0,j]*(1-y)+S[2,j]*y for j in (0,2)]
        B = (S[1,1]*(1-y)+S[3,1]*y)*Q(1,2)
        t = (1-y,P(1))
        w = (y*B*u, (A+D)*Q(1,2)*(u-v)-A*u)
        return f, y*(1-y), U*(u-v)**2, u**2, [t,t,w,w,t]
    f, A, B = other()[n]
    if n in (1,59520):
        return f, y*(1-y), A, B, [(y,P(1))]*5
    if n == 1102:
        a, b = (1+y,P(1)), (1-y,P(1))
        return f, 1-y*y, A, B, [a,(y*y-2*y-1,P(4)),b,b,a]
    assert n == 281
    # X = doubled cosine of the first pair, y = 3-6 X^2.
    x = X
    y = 3-6*x*x
    r = 1-x*x
    a, b = (1+x,P(1)), (x+2*x*x-1,y)
    w = (-x*x-y*r, y-2*x*x+1)
    return f.at(y), r, A.at(y), B.at(y), [a,a,b,b,w]


def unit(a, f):
    # Bezout: nonzero at every root of f.
    return len(common(a % f, f)) == 1


def principal(H, I, f):
    if not I:
        return P(1)
    def expand(rows, cols):
        if not rows:
            return P(1)
        return sum((-1)**j*H[rows[0]][v]*expand(rows[1:],cols[:j]+cols[j+1:])
                   for j,v in enumerate(cols)) % f
    return expand(I,I)


def walsh(n, N, g, p, swap, signs, rank, assume_axes):
    f, r, A, B, lines = param(n, g)
    def mul(a,b):
        u,v = a
        w,z = b
        return (u*w-r*v*z) % f, (u*z+v*w) % f

    # Use only the physical slots. Keep the common denominator.
    factors = [None]*4
    norm = P(1)
    axes = []
    for i,j in enumerate(p):
        if j == 4:
            continue
        a,b = lines[i]
        # z after a swap is -conj(z), a sign on sine conjugates z.
        d = (a*a+r*b*b) % f
        re = ((a*a-r*b*b)*(-1)**(swap >> i & 1)) % f
        im = (2*a*b*(-1)**(signs >> j & 1)) % f
        assert (re**2+r*im**2-d**2) % f == P(0)
        if im:
            assert unit(r*im, f)
        else:
            axes.append(j)
        factors[j] = [(d,P(0)), (re,im)]
        norm = (norm*d) % f
    assert set(axes) == assume_axes
    terms = {}
    for s in range(16):
        beta = Q(sum((-1)**((N >> u & 1)+(u & s).bit_count())
                     for u in range(16)),16)
        if not beta:
            continue
        m = P(beta), P(0)
        I = [0]
        for j in range(4):
            bit = s >> j & 1
            m = mul(m, factors[j][bit])
            if bit:
                I.append(j+1)
        terms[tuple(I)] = m
    a,b = (sum(z) for z in zip(*terms.values()))
    mag,zero = mul((a,b),(a,-b))
    assert not zero and unit(norm*B*mag, f)
    assert not (B*mag-A*norm**2) % f

    # theta0 chosen by conjugating the Walsh sum. The weights below
    # omit the same positive divisor M*norm^2 throughout.
    grad = [P(0)]*5
    H = [[P(0)]*5 for _ in range(5)]
    for I,m in terms.items():
        C,S = mul((a,-b),m)
        for i in I:
            grad[i] -= S
            for j in I:
                H[i][j] += C
    assert all(not z for z in grad) and H[0][0] == mag
    assert any(unit(principal(H,I,f),f) for I in combinations(range(5),rank))
    # H is PSD at the proved maximum, so vanishing of all principal
    # minors one size larger suffices for the upper bound.
    assert all(not principal(H,I,f) for I in combinations(range(5),rank+1))


def tables():
    part, detail = {}, {}
    for line in Path('README.md').read_text().splitlines():
        if not line.startswith('|'):
            continue
        cells = [s.strip() for s in line.strip('|').split('|')]
        if cells[0] in ('Yes','No'):
            for N in map(int,cells[2].split(',')):
                assert N not in part
                part[N] = (cells[0]=='Yes',cells[1]=='Yes')
        elif cells[0][0].isdigit():
            for N in map(int,cells[0].split(',')):
                assert N not in detail
                detail[N] = (cells[1]=='Yes',cells[2],int(cells[3]))
    sizes = {int(x.split()[0]):int(x.split()[1])
             for x in Path('base/printed_appendix2.txt').read_text().splitlines()
             if x and not x.startswith('#')}
    assert sizes == base.ww_orbits()[0]
    assert sizes.keys() == part.keys() == detail.keys()
    for N,(A,kind,r) in detail.items():
        exact = A and kind=='2 points'
        assert part[N] == (exact,exact and r==5)
    assert [sum(sizes[N] for N in part if part[N][i]) for i in (0,1)] == [24608,24352]
    return detail


def line_check():
    # Coefficients of cos(m h) and sin(m h) on the physical line of proof §7.
    for N in (318,383):
        cos, sin = [Q(0)]*4, [Q(0)]*4
        for s in range(16):
            beta = Q(sum((-1)**((N >> u & 1)+(u & s).bit_count())
                         for u in range(16)),16)
            k = (s & 7).bit_count() - (s >> 3)
            j = (1+s.bit_count()) % 4
            cos[abs(k)] += beta*(1,0,-1,0)[j]
            sin[abs(k)] += beta*(0,1,0,-1)[j]*((k>0)-(k<0))
        assert not any(sin)
        assert cos == ([0,2,0,0] if N==318 else [0,Q(9,4),0,Q(-1,4)])


def main():
    line_check()
    detail = tables()
    maps = {}
    for row in Path('base/maps.txt').read_text().splitlines()[1:]:
        n,N,p,a,k,_ = row.split()
        maps[int(N)] = (int(n),list(map(int,p)),int(a),int(k))
    dims = {0:4, 3:1, 831:1, 301:1, 15:2, 60:2, 857:2}
    done = set()
    for _,g,groups in base.read('base/table.json'):
        for key,L in groups.items():
            for N in L:
                n,p,a,k = maps.get(N,(N,list(range(5)),0,0))
                assert n == int(key) and N not in done
                done.add(N)
                A,kind,r = detail[N]
                axes = set()
                if n in base.tangents():
                    axes = {p[i] for i,z in enumerate(base.tangents()[n][2])
                            if not z and p[i] < 4}
                if n in dims:
                    assert kind == 'Dimension '+str(dims[n]) and A
                else:
                    count = 4 if n in (25,27,281,854) else 2
                    assert kind == str(count)+' points' and A == (not axes)
                walsh(n, N, g, p, a, k, r, axes)
    assert done == detail.keys()
    print('Result tables, word counts, 39 exact Walsh scores, gradients,')
    print('physical axes at witnesses and full five-angle Hessian ranks agree.')


if __name__ == '__main__':
    main()
