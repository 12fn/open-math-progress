"""Two loci, haplotypes: P_M/P_U < 2 for every N >= 1 and every mutation rate 0 < u < 1.

Written from the verbal model in Section 2 of the paper, using neither the
equations in its Figs. 10 and 11 nor any other program in this folder.
Standard library only. All arithmetic is on exact integers.

Four ancestral lines are followed back in time: at each of two loci, one line
from each of the two sampled gametes. What matters is which lines sit in the
same gamete. The match event at a locus is that its two lines meet before
either of them has met a mutation.

D = 2N is the number of gametes and Q = (1-u)^2. A polynomial in (D, Q) is a
dict from exponent pairs to integers.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product


def add(a, b, k=1):
    r = defaultdict(int, a)
    for m, c in b.items():
        r[m] += k*c
    return {m: c for m, c in r.items() if c}


def mul(a, b):
    r = defaultdict(int)
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            r[i+k, j+l] += c*d
    return {m: c for m, c in r.items() if c}


def times(*ps):
    r = {(0, 0): 1}
    for p in ps:
        r = mul(r, p)
    return r


def derivative(p):
    return {(i-1, j): i*c for (i, j), c in p.items() if i}


ONE, D, Q = {(0, 0): 1}, {(1, 0): 1}, {(0, 1): 1}


def number(p, d, q):
    return sum(c*Fraction(d)**i*Fraction(q)**j for (i, j), c in p.items())


# Lines are (locus, side). A state lists the gamete holding each surviving
# line. None means that the locus is finished: its two lines have met.
START = ((0, 1), (0, 1))
LOCI = (0, 1)


def normal(state):
    """Forget the names of gametes, the order of loci and the order of sides."""
    best = None
    for swap in (state, state[::-1]):
        for f0, f1 in product((0, 1), repeat=2):
            t = [None if s is None else s[::-1] if f else s
                 for s, f in zip(swap, (f0, f1))]
            name = {}
            u = tuple(None if s is None else tuple(name.setdefault(g, len(name)) for g in s)
                      for s in t)
            key = tuple((s is None, s or ()) for s in u)
            if best is None or key < best[0]:
                best = (key, u)
    return best[1]


def namings(n):
    """Ways to draw n times, up to names: tuples such as (0,1,0,2)."""
    def go(t, k):
        if len(t) == n:
            yield tuple(t), k
            return
        for i in range(k+1):
            yield from go(t+[i], max(k, i+1))
    return go([], 0)


def step(state, mating):
    """Law of the state one generation earlier, multiplied by the returned scale.

    Each occupied gamete draws its parents. Then each of its loci picks one of
    the two parental gametes with a fair bit. All draws and bits are listed.
    """
    gametes = sorted({g for s in state if s for g in s})
    n = len(gametes)
    slots = 2*n if mating == 'U' else n
    count = defaultdict(int)
    for draw, k in namings(slots):
        for bits in product((0, 1), repeat=2*n):
            def parent(g, locus):
                i = gametes.index(g)
                b = bits[2*i+locus]
                return draw[2*i+b] if mating == 'U' else (draw[i], b)
            new = []
            for locus in LOCI:
                if state[locus] is None:
                    new.append(None)
                    continue
                a, b = (parent(g, locus) for g in state[locus])
                new.append(None if a == b else (a, b))
            count[tuple(new), k] += 1
    out = defaultdict(dict)
    for (new, k), c in count.items():
        # U: k different gametes among D in D(D-1)...(D-k+1) ways, out of D^(2n).
        # M: k different couples among N = D/2 in D(D-2)...(D-2k+2)/2^k ways, out of (D/2)^n.
        ways = {(0, 0): c if mating == 'U' else c*2**(n-k)}
        for i in range(k):
            ways = mul(ways, add(D, ONE, -i if mating == 'U' else -2*i))
        key = normal(new)
        out[key] = add(out[key], ways)
    scale = {(slots, 0): 4**n}
    total = {}
    for p in out.values():
        total = add(total, p)
    assert total == scale, 'the probabilities must sum to one'
    return dict(out), scale


def determinant(m):
    if not m:
        return ONE
    r = {}
    for j, p in enumerate(m[0]):
        if p:
            minor = [row[:j]+row[j+1:] for row in m[1:]]
            r = add(r, mul(p, determinant(minor)), (-1)**j)
    return r


def solve(mating):
    """P = numerator/denominator, from the equations  x = (no mutation) * sum over earlier states."""
    done = (None, None)
    states, rows = [normal(START)], []
    i = 0
    while i < len(states):
        law, scale = step(states[i], mating)
        for t in law:
            if t != done and t not in states:
                states.append(t)
        rows.append((law, scale))
        i += 1
    a, b = [], []
    for s, (law, scale) in zip(states, rows):
        copies = sum(2 for x in s if x)      # surviving lines, each unmutated
        f = {(0, copies//2): 1}
        a.append([add(scale if t == s else {}, mul(f, law.get(t, {})), -1) for t in states])
        b.append(mul(f, law.get(done, {})))
    den = determinant(a)
    num = determinant([[b[i]]+a[i][1:] for i in range(len(states))])
    return strip(num, den) + (states,)


def strip(num, den):
    """Cancel common integers, powers of D and Q, and factors D-1, D-2, D-3."""
    from math import gcd
    for v in (0, 1):
        k = min(m[v] for p in (num, den) for m in p)
        num, den = ({(m[0]-k*(v == 0), m[1]-k*(v == 1)): c for m, c in p.items()} for p in (num, den))
    g = 0
    for p in (num, den):
        for c in p.values():
            g = gcd(g, c)
    num, den = ({m: c//g for m, c in p.items()} for p in (num, den))
    for root in (1, 2, 3, 4):
        while True:
            a, b = divide(num, root), divide(den, root)
            if a is None or b is None:
                break
            num, den = a, b
    return num, den


def divide(p, root):
    """p/(D-root), or None if it does not divide."""
    byq = defaultdict(dict)
    for (i, j), c in p.items():
        byq[j][i] = c
    out = {}
    for j, coef in byq.items():
        carry = 0
        for i in range(max(coef), -1, -1):
            carry = carry*root + coef.get(i, 0)
            if i:
                if carry:
                    out[i-1, j] = carry
            elif carry:
                return None
    return out


def shifted(p, d0):
    """Coefficients of p*(1+s)^deg after D = d0+x and Q = 1/(1+s)."""
    deg = max(j for _, j in p)
    dp, qp = [ONE], [ONE]
    for _ in range(max(i for i, _ in p)):
        dp.append(mul(dp[-1], {(1, 0): 1, (0, 0): d0}))
    for _ in range(deg):
        qp.append(mul(qp[-1], {(0, 1): 1, (0, 0): 1}))
    r = {}
    for (i, j), c in p.items():
        r = add(r, mul(dp[i], qp[deg-j]), c)
    return r


def signs(p, d0):
    """The common sign of all coefficients of shifted(p, d0), or 0. Also their number."""
    r = shifted(p, d0)
    s = {c > 0 for c in r.values()}
    covers_zero = any(i == 0 for i, _ in r)      # a term free of x, so x = 0 is included
    return (0 if len(s) > 1 or not covers_zero else 1 if s == {True} else -1), len(r)


def positive(factors, d0=2):
    """Is the product of the factors positive for all D >= d0 and 0 < Q < 1, by signs alone?"""
    sign, terms = 1, 0
    for p in factors:
        g, n = signs(p, d0)
        sign, terms = sign*g, terms+n
    return sign == 1, terms


def require(ok, text):
    if not ok:
        raise SystemExit('FAIL: '+text)
    print('ok  ', text)


def displayed(mating):
    """The equations displayed in two-loci.md: {state: {earlier state: coefficient as a function of D}}."""
    f = {(n, k): (lambda d, n=n, k=k: Fraction([1, d, d*(d-1), d*(d-1)*(d-2), d*(d-1)*(d-2)*(d-3)][k], d**n))
         for n in range(5) for k in range(5)}
    x2, x3, x4, e, one = 'x2', 'x3', 'x4', 'e', '1'

    def rows(d):
        g = {k: v(d) for k, v in f.items()}
        r4 = {x4: g[4, 4], x3: 4*g[4, 3], e: 2*g[4, 3]+4*g[4, 2], x2: 2*g[4, 2], one: g[4, 2]+g[4, 1]}
        r3 = {x3: g[3, 3], x2: g[3, 2], e: 2*g[3, 2], one: g[3, 1]}
        r2 = {x2: g[2, 2], one: g[2, 1]}
        if mating == 'U':
            a, b = r4, r4
            c = r3
        else:
            t = Fraction(1, d*d)
            a = {x4: (d-2)*(d-3)*t, x3: 3*(d-2)*t, e: 2*(d-1)*t, x2: t, one: t}
            b = {x4: Fraction(d-2, d), x2: Fraction(1, d), one: Fraction(1, d)}
            c = {x3: Fraction(d-2, d), e: Fraction(2, d)}

        def mix(*parts):
            r = defaultdict(Fraction)
            for w, p in parts:
                for k, v in p.items():
                    r[k] += w*v
            return {k: v for k, v in r.items() if v}
        h, q = Fraction(1, 2), Fraction(1, 4)
        return {x4: mix((1, r4)), x3: mix((h, a), (h, r3)), x2: mix((q, b), (h, c), (q, r2)),
                e: mix((1, {e: 1-Fraction(1, d), one: Fraction(1, d)}))}
    return rows


NAME = {((0, 1), (0, 1)): 'x2', ((0, 1), (0, 2)): 'x3', ((0, 1), (2, 3)): 'x4', (None, None): '1'}


def label(state):
    return 'e' if state.count(None) == 1 else NAME[state]


if __name__ == '__main__':
    nu, du, su = solve('U')
    nm, dm, sm = solve('M')
    require({label(s) for s in su} == {label(s) for s in sm} == {'x2', 'x3', 'x4', 'e'}, 'four states in each scheme')
    for mating in 'UM':
        rows = displayed(mating)
        same = True
        for s in su:
            law, scale = step(s, mating)
            for d in range(2, 13):       # degrees are at most 8 after multiplying by the scale
                got = {label(t): number(p, d, 1)/number(scale, d, 1) for t, p in law.items()}
                same = same and {k: v for k, v in got.items() if v} == rows(d)[label(s)]
        require(same, f'scheme {mating}: the equations displayed in two-loci.md follow from the model')

    # F = P_M/P_U = top/bottom
    top, bottom = mul(nm, du), mul(dm, nu)
    twice = {m: 2*c for m, c in bottom.items()}
    ok, n = positive([dm, nu, nm, du])
    require(ok, f'numerators and denominators of P_M and P_U: one sign, {n} coefficients')
    ok, n = positive([add(twice, top, -1), bottom])
    require(ok, f'2 - F > 0 for all N >= 1: {n} coefficients')
    slope = add(mul(derivative(top), bottom), mul(top, derivative(bottom)), -1)
    ok, n = positive([slope])
    require(ok, f'dF/dD > 0 for all real D >= 2: {n} coefficients')
    ok, n = positive([add(top, bottom, -1), bottom], 4)
    require(ok, f'F - 1 > 0 for all N >= 2: {n} coefficients')
    at_one = {(0, j): c for (i, j), c in shifted(add(bottom, top, -1), 2).items() if i == 0}
    sign = {c > 0 for (i, j), c in shifted(bottom, 2).items() if i == 0}
    require(len(sign) == 1 and {c > 0 for c in at_one.values()} == sign, 'F < 1 for N = 1')
    k = max(i for i, _ in bottom)
    lead = lambda p: {(0, j): c for (i, j), c in p.items() if i == k}
    require(max(i for i, _ in top) == k and lead(top) == lead(twice) and signs(lead(bottom), 2)[0] != 0,
            'F tends to 2 as N grows, at each fixed u')

    # Known values, and claims that must be rejected.
    F = lambda N, u: number(top, 2*N, (1-Fraction(u))**2)/number(bottom, 2*N, (1-Fraction(u))**2)
    j = min(j for _, j in bottom)
    for N in (1, 2, 3, 10000):
        low = lambda p: sum(c*Fraction(2*N)**i for (i, l), c in p.items() if l == j)
        if low(top)/low(bottom) != Fraction(4*N, 2*N+3):
            raise SystemExit('FAIL: limit')
    print('ok   the limit u -> 1 is 2D/(D+3)')
    table = {'1/10': '1.9953', '1/40': '1.9402', '1/100': '1.7226', '1/200': '1.3972', '1/1000': '1.0259'}
    require(all(f'{float(F(10000, u)):.4f}' == v for u, v in table.items()),
            'N = 10000: ' + ', '.join(f'F({u}) = {v}' for u, v in table.items()))
    require(not positive([add({m: 1999*c for m, c in bottom.items()}, {m: 1000*c for m, c in top.items()}, -1),
                          bottom])[0], 'control: the false bound 1.999 is rejected')
    require(not positive([add(top, bottom, -1), bottom])[0], 'control: F > 1 for N = 1 is rejected')
    print('PASS two loci')
