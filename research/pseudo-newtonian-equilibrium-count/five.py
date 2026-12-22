"""Exact counts at chosen parameters, with integers and rational numbers only.
Covers the five-equilibria point at mu = 1/4 (exact and rounded), and what
happens where mergers coincide. Standard library, no floating point. The
value mu1 is marked 'numerical' because it assumes a single crossing."""
from fractions import Fraction as Q

def mul(p, q):
    r = [Q(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i+j] += a*b
    return r

def power(p, n):
    r = [Q(1)]
    for _ in range(n):
        r = mul(r, p)
    return r

def value(p, x):
    r = Q(0)
    for c in reversed(p):
        r = r*x+c
    return r

def sturm(p):
    while p[-1] == 0:
        p = p[:-1]
    chain = [p, [i*c for i, c in enumerate(p)][1:]]
    while True:
        a, b = list(chain[-2]), chain[-1]
        while len(a) >= len(b):
            c, k = a[-1]/b[-1], len(a)-len(b)
            for i, v in enumerate(b):
                a[k+i] -= c*v
            a.pop()
        while a and a[-1] == 0:
            a.pop()
        if not a:
            return chain
        chain.append([-v/abs(a[-1]) for v in a])

def changes(chain, x):
    if x == 'inf':
        v = [p[-1] for p in chain]
    elif x == '-inf':
        v = [p[-1]*(-1)**(len(p)-1) for p in chain]
    else:
        v = [value(p, x) for p in chain]
    v = [t for t in v if t]
    return sum((s > 0) != (t > 0) for s, t in zip(v, v[1:]))

def axis(m, q):
    """Distinct equilibria (left, between, right) on the axis, by Sturm chains."""
    a, out = 1-m, []
    A, B = [m, Q(1)], [-a, Q(1)]
    for sa, sb, lo, hi in ((-1, -1, '-inf', -m), (1, -1, -m, a), (1, 1, a, 'inf')):
        total = [Q(0)]*10
        if q:
            terms = ((Q(1), mul([Q(0), Q(1)], mul(power(A, 4), power(B, 4)))),
                     (-a*sa, mul(power(A, 2), power(B, 4))),
                     (q*a**3*sa, power(B, 4)),
                     (-m*sb, mul(power(B, 2), power(A, 4))),
                     (q*m**3*sb, power(A, 4)))
        else:                             # Newtonian: smaller denominators
            terms = ((Q(1), mul([Q(0), Q(1)], mul(power(A, 2), power(B, 2)))),
                     (-a*sa, power(B, 2)), (-m*sb, power(A, 2)))
        for coeff, poly in terms:
            for i, c in enumerate(poly):
                total[i] += coeff*c
        chain = sturm(total)
        assert all(x in ('inf', '-inf') or value(total, x) for x in (lo, hi))
        out.append(changes(chain, lo)-changes(chain, hi))
    return tuple(out)

def h(r):
    return r*r*(1-r**3)

def bisect(test, lo, hi, n=120):
    """Shrink [lo, hi] with test(lo) true and test(hi) false."""
    for _ in range(n):
        mid = (lo+hi)/2
        lo, hi = (mid, hi) if test(mid) else (lo, mid)
    return lo, hi

C = bisect(lambda x: x**3 < Q(2, 5), Q(0), Q(1))        # critical radius c
H = (Q(3, 5)*C[0]**2, Q(3, 5)*C[1]**2)                  # H = h(c)

def radii(level):
    """Enclosures of the positive roots of h(r) = level, for rational level."""
    if level > H[1]:
        return []
    assert level < H[0], 'level too close to H'
    return [bisect(lambda r: h(r) < level, Q(0), C[0]),
            bisect(lambda r: h(r) > level, C[1], Q(1))]

def pairs(ra, rb):
    k = 0
    for r in ra:
        for s in rb:
            if r[0]+s[0] > 1:
                k += 1
            else:
                assert r[1]+s[1] < 1, 'undecided pair'
    return k

def total(m, eps):
    q = 3*eps/2
    ax, k = axis(m, q), pairs(radii(q*(1-m)**2), radii(q*m*m))
    return sum(ax)+2*k, ax, k

def on_curve(m):
    """Exact count at eps = 2H/(3(1-m)^2), where the two radii about the heavier
    mass merge at c. The axial count never increases with eps, so equal counts at
    both ends of the enclosure of eps settle it (PROOF.md, section 3)."""
    lo, hi = (x/(1-m)**2 for x in H)
    ax = axis(m, lo)
    assert ax == axis(m, hi)
    if m == Q(1, 2):
        small = [C]                       # both masses have the one radius c
    else:
        a, b = radii(lo*m*m), radii(hi*m*m)
        small = [(min(x[0], y[0]), max(x[1], y[1])) for x, y in zip(a, b)]
    k = pairs([C], small)
    return sum(ax)+2*k, ax, k

def show(name, res):
    print('%-50s total %2d   axis %s   mirror pairs %d' % (name, *res))

def decimal(x, n):
    d = x.numerator*10**n//x.denominator
    s = str(d).rjust(n+1, '0')
    return s[:-n]+'.'+s[-n:]

def main():
    m = Q(1, 4)
    e = [2*x/(3*(1-m)**2) for x in H]
    print('mu = 1/4, eps = 32H/27 =', decimal(e[0], 24))
    assert decimal(e[0], 24) == decimal(e[1], 24)
    show('at the exact value', on_curve(m))
    for d in ('0.38605', '0.386050505', '0.386050506', '0.38606'):
        show('at the rounded value '+d, total(m, Q(d)))
    assert on_curve(m)[0] == 5
    assert [total(m, Q(d))[0] for d in ('0.38605', '0.38606')] == [7, 3]

    print('Newtonian value eps = 0:')
    for m in (Q(1, 4), Q(1, 2)):
        ax = axis(m, Q(0))
        show('  mu = %s' % m, (sum(ax)+2, ax, 1))        # both radii equal 1

    print('mu = 1/2, where mergers coincide:')
    m = Q(1, 2)
    for name, x in (('17/48', Q(17, 48)), ('0.4030615406', None), ('7/12', Q(7, 12))):
        if x is None:
            res = [total(m, Q(d)) for d in ('0.4030615', '0.4030616')]
            assert res[0][2] == res[1][2] == 3
            show('  eps = 0.4030615', res[0])
            show('  at the double merger between (one root each side)', (1+1+1+2*3, (1, 1, 1), 3))
            show('  eps = 0.4030616', res[1])
            continue
        show('  just below '+name, total(m, x-Q(1, 10**9)))
        ax, r = axis(m, 3*x/2), radii(3*x/8)
        if name == '7/12':
            assert h(Q(1, 2)) == 3*x/8     # small radius exactly 1/2: the pair is at the centre
            k = 3
        else:
            k = pairs(r, r)
        show('  exactly '+name, (sum(ax)+2*k, ax, k))
        show('  just above '+name, total(m, x+Q(1, 10**9)))
    show('  just below 8H/3 = '+decimal(8*H[0]/3, 10), total(m, Q('0.8686136')))
    show('  exactly 8H/3', on_curve(m))
    show('  just above 8H/3', total(m, Q('0.8686137')))

    print('Along eps = 2H/(3(1-mu)^2), grid mu = 0.005, 0.010, ..., 0.495:')
    seen = {}
    for i in range(5, 500, 5):
        n = on_curve(Q(i, 1000))[0]
        seen.setdefault(n, []).append(i/1000)
    for n, v in sorted(seen.items()):
        runs, start = [], v[0]
        for a, b in zip(v, v[1:]+[9]):
            if b-a > .0051:
                runs.append('%.3f to %.3f' % (start, a))
                start = b
        print('  total', n, 'for mu =', ', '.join(runs))
    # c + s = 1 for the smaller radius s about the lighter mass: (mu/(1-mu))^2 = h(1-c)/H
    ratio = h(1-C[0])/H[0]
    k = bisect(lambda x: x*x < ratio, Q(0), Q(1))[0]
    print('  five changes to seven at mu0 =', decimal(k/(1+k), 12))
    l, r = Q(7, 20), Q(2, 5)
    for _ in range(30):
        mid = (l+r)/2
        l, r = (mid, r) if sum(axis(mid, H[0]/(1-mid)**2)) == 3 else (l, mid)
    print('  seven changes to five at mu1 =', decimal(l, 9), ' (numerical: one crossing assumed)')
    print('  there eps =', decimal(2*H[0]/(3*(1-l)**2), 7),
          'and the right-hand axial merger adds: total 6 at that point')
    print('All assertions passed.')

if __name__ == '__main__':
    main()
