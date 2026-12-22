"""Second AI check of additions.md, section 1. Needs sympy and mpmath.

Star with zero offsets, centres held at a fixed distance, height H = H_*.
The changes of plan angle are obtained by solving the squared distance equations
order by order. The referee's program expands the inverse cosine instead.
Part 1: the fourth-order coefficient for even n, its only root, no exact zero.
Part 2: interval arithmetic for the sign of the coefficient, all pairs up to a given n.
Usage: python3 checks/centre_bar.py [largest n for part 2, default 21]
"""
import sys
from math import gcd
import sympy as sp
from mpmath import mp, iv, mpf

mp.dps = 50
iv.dps = 40
s, c, H, t = sp.symbols('s c H t')
X1, Y1, X2, Y2 = sp.symbols('X1 Y1 X2 Y2')


def orders(e):
    """Angle change (times c) on a strut (e=-1) or crossing cable (e=1), orders 1..4.

    Heights move by t*X1+t^2*X2 (upper) and t*Y1+t^2*Y2 (lower), centres fixed, spokes of length 1.
    The plan angle is -pi/2+e*phi+L, with cosine C=e*s and sine -c at L=0."""
    X, Y, C = t*X1+t**2*X2, t*Y1+t**2*Y2, e*s
    l = sp.symbols('l1:5')
    L = sum(l[k]*t**(k+1) for k in range(4))
    radii = (1-X**2/2-X**4/8)*(1-Y**2/2-Y**4/8)
    eq = sp.expand(radii*(C*(1-L**2/2+L**4/24)+c*(L-L**3/6))-(C+H*(X-Y)-X*Y))
    known = {}
    for k in range(4):
        r = sp.expand(eq.coeff(t, k+1).subs(known))
        assert sp.expand(r.coeff(l[k], 1)-c) == 0
        known[l[k]] = sp.expand(-r.subs(l[k], 0)/c)
    return [sp.expand(c*known[v]) for v in l]


STRUT, CROSS = orders(-1), orders(1)


def part1():
    tot = [0]*4
    for q in (1, -1):
        for k in range(4):
            tot[k] += (STRUT[k].subs({X1: q, Y1: -q})-CROSS[k].subs({X1: q, Y1: q}))/2
    d = 1-s*s

    def crit(z):
        z = sum(v*H**(i % 2)*(d*(1-s)/s)**(i//2)*c**(j % 2)*d**(j//2)
                for (i, j), v in sp.Poly(sp.expand(sp.expand(z)*c**8), H, c).terms())
        return sp.simplify(z/d**4)
    assert all(crit(z) == 0 for z in tot[:3])
    q4 = crit(tot[3])
    best = sp.solve([sp.diff(q4, X2), sp.diff(q4, Y2)], [X2, Y2], dict=True)[0]
    top = sp.simplify(sp.expand(sp.simplify(q4.subs(best))).subs(H**2, d*(1-s)/s))
    quint = 5*s**5+4*s**4+2*s**3+2*s**2-2*s-2
    assert sp.simplify(top-(1-s)*quint/(s**3*(s-2)*(s+1))) == 0
    y = sp.Symbol('y')
    p = sp.Poly(sp.expand(32*quint.subs(s, y/2)), y)
    assert p.LC() == 5 and p.content() == 1 and p.is_irreducible
    root, = [r for r in sp.Poly(quint, s).nroots(n=25) if r.is_real and r > 0]
    print('OK  even n: formula for c4, its root s =', sp.N(root, 12), ' v/n =', sp.N(sp.asin(root)/sp.pi, 12))
    print('OK  2*sin(pi v/n) is never a root: the polynomial is irreducible with leading coefficient 5')


def coefficient(n, v):
    """Interval enclosure of the reduced fourth-order coefficient, per ring point."""
    pi = iv.pi
    S = iv.sin(pi*v/n)
    d = 1-S*S
    b = iv.sin(pi*(n//2)/n)**2
    x = S*(iv.sqrt(1+b*(b/(S*S)-1))-1)/b
    h2 = d*x/S
    M = S+x
    m = next(k for k in range(1, n) if (k*v-n//2) % n == 0)
    cs = [iv.cos(2*pi*k/n) for k in range(n)]
    sn = [iv.sin(2*pi*k/n) for k in range(n)]
    k = m*v % n
    cd, sd = ((1+x)*cs[k]-(1-x))/(2*M), -(1+x)*sn[k]/(2*M)   # cos and sin of the phase shift
    if n % 2 == 0:
        U = [iv.mpf((-1)**i) for i in range(n)]
        W = [-u for u in U]
        basis = [([iv.mpf(1)]*n, [iv.mpf(0)]*n), ([iv.mpf(0)]*n, [iv.mpf(1)]*n)]
    else:
        r = iv.sqrt(2)
        U = [r*cs[m*i % n] for i in range(n)]
        W = [r*(cs[m*i % n]*cd-sn[m*i % n]*sd) for i in range(n)]
        one, zero = [iv.mpf(1)]*n, [iv.mpf(0)]*n
        c2 = [cs[2*m*i % n] for i in range(n)]
        s2 = [sn[2*m*i % n] for i in range(n)]
        basis = [(f, zero) for f in (one, c2, s2)]+[(zero, f) for f in (one, c2, s2)]
    fs = []
    for f in (STRUT[3], CROSS[3]):
        fs.append([(mon, co) for mon, co in sp.Poly(sp.expand(f*c**8), X1, Y1, X2, Y2, H, c, s).terms()])
    hh, cc = iv.sqrt(h2), iv.sqrt(d)
    N = len(basis)
    const, grad, hess = iv.mpf(0), [iv.mpf(0)]*N, [[iv.mpf(0)]*N for _ in range(N)]
    for sign, terms, shift in ((1, fs[0], 0), (-1, fs[1], v)):
        # collect as polynomial in X1,Y1 for each second-order monomial
        table = {}
        for (i, j, p, q, eh, ec, es), co in terms:
            val = iv.mpf(int(co.p))/int(co.q)*hh**eh*cc**(ec-8)*S**es
            table.setdefault((p, q), []).append((i, j, val))
        for i0 in range(n):
            j0 = (i0+shift) % n
            u, w = U[i0], W[j0]
            up = [iv.mpf(1), u, u*u, u*u*u, u*u*u*u]
            wp = [iv.mpf(1), w, w*w, w*w*w, w*w*w*w]
            val = {k: sign*sum((vv*up[i]*wp[j] for i, j, vv in L), iv.mpf(0)) for k, L in table.items()}
            const += val.get((0, 0), 0)
            for a in range(N):
                fa, ga = basis[a][0][i0], basis[a][1][j0]
                grad[a] += val.get((1, 0), 0)*fa+val.get((0, 1), 0)*ga
                for e in range(N):
                    fe, ge = basis[e][0][i0], basis[e][1][j0]
                    hess[a][e] += 2*val.get((2, 0), 0)*fa*fe+2*val.get((0, 2), 0)*ga*ge
                    hess[a][e] += val.get((1, 1), 0)*(fa*ge+fe*ga)
    # maximise const + grad.y + y.hess.y/2 by elimination. Pivots must be negative.
    value = const/n
    g = [z/n for z in grad]
    A = [[z/n for z in r] for r in hess]
    for k in range(N):
        assert A[k][k].b < 0
        value -= g[k]*g[k]/(2*A[k][k])
        for i in range(k+1, N):
            f = A[i][k]/A[k][k]
            g[i] -= f*g[k]
            for j in range(k+1, N):
                A[i][j] -= f*A[k][j]
    return value


def part2(top):
    pos, neg = [], []
    for n in range(4, top+1):
        for v in range(1, n//2+1):
            if gcd(n, v) > 1 or 2*v == n-1 or 2*v == n:
                continue
            q = coefficient(n, v)
            if n <= 12:
                print('   (%d,%d) c4 = %s' % (n, v, mp.nstr(mpf(q.mid), 9)))
            assert q.a > 0 or q.b < 0
            (pos if q.a > 0 else neg).append((n, v))
    for par in (0, 1):
        P = max((mpf(v)/n, n, v) for n, v in pos if n % 2 == par)
        Q = min((mpf(v)/n, n, v) for n, v in neg if n % 2 == par)
        print('OK ', 'odd ' if par else 'even', 'n <=', top, ': all signs certified. Largest v/n with a flex',
              mp.nstr(P[0], 6), P[1:], ', smallest rigid', mp.nstr(Q[0], 6), Q[1:])
    print('   total', len(pos), 'flexible and', len(neg), 'rigid pairs')
    return pos, neg


if __name__ == '__main__':
    part1()
    part2(int(sys.argv[1]) if len(sys.argv) > 1 else 21)
