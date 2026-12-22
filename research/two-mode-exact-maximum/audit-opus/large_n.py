"""High-precision tests of Sections 3-6 and 9 of proof.md, written from the definitions.

Eigen data are obtained from the matrix J by a generic symmetric eigensolver or by
Newton iteration on (J - mu) t = 0, never from the author's recurrence code.
"""
import itertools
from mpmath import mp, mpf, sqrt, matrix, floor, ceil, polyroots

mp.dps = 80


def consts(m):
    q = m - 1
    r = [x.real for x in polyroots([1, 0, -2 * m, -2 * m * m], maxsteps=500, extraprec=300)
         if abs(x.imag) < mpf(10) ** -30 and x.real > 0]
    c = [r[0]]
    for i in range(2, q + 1):
        pr = mpf(1)
        for x in c:
            pr *= x
        c.append(sqrt(2 * m / pr))
    return c, 4 * m / c[0] ** 2 + 6 * mpf(m) ** 2 / c[0] ** 3


def scales(m, n):
    L = [sqrt(mpf(n) / m)]
    for _ in range(m - 2):
        L.append(sqrt(L[-1]))
    return L


def perron(d):
    """top eigenpair of the tridiagonal matrix with diagonal d, unit off-diagonals;
    the residual of the full matrix equation and positivity are asserted."""
    m = len(d)

    # delta = mu - d0 = r_1(delta), a strongly contracting fixed point when gaps are large
    delta = mpf(0)
    for _ in range(4 * mp.dps):
        r = mpf(0)
        for i in range(m - 1, 0, -1):
            r = 1 / (d[0] - d[i] + delta - r)
        done = abs(r - delta) < mpf(10) ** (-mp.dps + 5)
        delta = r
        if done:
            break
    else:
        raise RuntimeError('eigenvalue iteration')
    mu = d[0] + delta
    rs = []
    r = mpf(0)
    for i in range(m - 1, 0, -1):
        r = 1 / (mu - d[i] - r)
        rs.append(r)
    t = [mpf(1)]
    for r in reversed(rs):
        t.append(t[-1] * r)
    assert min(t) > 0
    # residual check against the matrix equation
    for i in range(m):
        z = d[i] * t[i] + (t[i - 1] if i else 0) + (t[i + 1] if i + 1 < m else 0) - mu * t[i]
        assert abs(z) < mpf(10) ** (-mp.dps + 15) * mu
    return mu, t


def D(m, n, s):
    d0 = (mpf(n) + m - 1 + sum(s)) / m
    d = [d0] + [d0 - x for x in s]
    mu, t = perron(d)
    lam = sqrt(mu)
    return (m + n - sum((1 + a / lam) * b for a, b in zip(d, t))) / sqrt(sum(b * b for b in t))


def Phi(m, n, s):
    R = sqrt(mpf(n) / m)
    return 2 * m * R * (m + n - 1 - R - D(m, n, s))


def gradhess(f, s, h):
    q = len(s)
    g = [mpf(0)] * q
    H = matrix(q, q)
    f0 = f(s)

    def at(*mv):
        x = list(s)
        for i, a in mv:
            x[i] += a
        return f(x)
    for i in range(q):
        a, b = at((i, h[i])), at((i, -h[i]))
        g[i] = (a - b) / (2 * h[i])
        H[i, i] = (a - 2 * f0 + b) / h[i] ** 2
        for j in range(i):
            H[i, j] = H[j, i] = (at((i, h[i]), (j, h[j])) - at((i, h[i]), (j, -h[j]))
                                - at((i, -h[i]), (j, h[j])) + at((i, -h[i]), (j, -h[j]))) / (4 * h[i] * h[j])
    return g, H


def optimum(m, n):
    c, a = consts(m)
    L = scales(m, n)
    s = [x * y for x, y in zip(c, L)]
    f = lambda x: Phi(m, n, x)
    for _ in range(60):
        h = [x * mpf(10) ** (-(mp.dps // 6)) for x in s]
        g, H = gradhess(f, s, h)
        step = mp.lu_solve(H, -matrix(g))
        s = [max(x + y, x / 2) for x, y in zip(s, step)]
        if max(abs(x) for x in step) < mpf(10) ** -12:
            break
    else:
        raise RuntimeError('no convergence')
    return c, a, L, s, H


def rule(m, n, p, a):
    q = m - 1
    out = []

    def go(i, suf):
        dev = sum(x - p[i + 1 + k] for k, x in enumerate(suf))
        if i:
            z = p[i] - dev / 2
            for x in {int(floor(z)), int(ceil(z))}:
                go(i - 1, (x,) + suf)
        else:
            z = p[0] - dev / a
            r = (-n - q - sum(suf)) % m
            b = int(floor((z - r) / m))
            for x in {r + m * b, r + m * int(ceil((z - r) / m))}:
                out.append((x,) + suf)
    go(q - 1, ())
    return out


def box(m, n, p, rad):
    """all admissible integer tuples within rad of the real optimum"""
    q = m - 1
    rngs = [range(max(1, int(ceil(p[i] - rad))), int(floor(p[i] + rad)) + 1) for i in range(1, q)]
    for suf in itertools.product(*rngs):
        r = (-n - q - sum(suf)) % m
        lo = int(ceil((p[0] - rad * m - r) / m))
        hi = int(floor((p[0] + rad * m - r) / m))
        for k in range(lo, hi + 1):
            yield (r + m * k,) + suf


if __name__ == '__main__':
    import random
    random.seed(5)
    print('-- rounding rule against a box of integer tuples around the real optimum')
    for m, exps, rad, reps in [(2, [2, 3, 4, 6, 9, 12, 16], 6, 6), (3, [3, 4, 5, 6, 8, 10, 14], 5, 4),
                               (4, [4, 5, 7, 9, 12], 3, 2)]:
        for e in exps:
            good = tot = 0
            mg = None
            for _ in range(reps):
                n = random.randrange(10 ** e, 2 * 10 ** e)
                c, a, L, p, H = optimum(m, n)
                cand = rule(m, n, p, a)
                assert len(cand) <= 2 ** (m - 1)
                best = max(cand, key=lambda s: D(m, n, s))
                sc = sorted(((D(m, n, s), s) for s in box(m, n, p, rad)), reverse=True)
                tot += 1
                good += sc[0][1] == best
                x = sc[0][0] - sc[1][0]
                mg = x if mg is None else min(mg, x)
                if sc[0][1] != best:
                    print('  RULE FAILS', m, n, sc[0], best)
            print('m', m, 'n~1e%d' % e, 'rule right', good, '/', tot, 'least margin', mp.nstr(mg, 4),
                  'p/(cL)', [mp.nstr(x / (y * z), 6) for x, y, z in zip(p, c, L)], flush=True)
    print('-- limits: c_i L_i H_ij, (3), (13), (23)-type constants')
    for m, e in [(2, 20), (3, 30), (4, 50), (5, 90)]:
        mp.dps = 80 + 3 * e
        n = 10 ** e
        c, a, L, p, H = optimum(m, n)
        q = m - 1
        print('m', m, 'n 1e%d' % e, 'a', mp.nstr(a, 8))
        for i in range(q):
            print('   ', [mp.nstr(c[i] * L[i] * H[i, j], 7) for j in range(q)])
        R = L[0]
        loss = m + n - 1 - R - D(m, n, p)
        lead = (c[0] + 2 * m / c[0] + m * m / c[0] ** 2) / (2 * m)
        print('    loss-lead', mp.nstr(loss - lead, 6),
              ' predicted next', mp.nstr(c[1] / (m * sqrt(R)), 6) if m > 2 else 'O(1/R)=%s/R' % mp.nstr((loss - lead) * R, 6))
        if m > 2:
            print('    (p1-c1R)/sqrtR', mp.nstr((p[0] - c[0] * R) / sqrt(R), 8), 'c2/a', mp.nstr(c[1] / a, 8))
        # Section 9 recurrence
        k = m / c[0]
        gam = [None] + [mpf(0)] * (q + 1)
        gam[1] = -(1 + k) - 2 * k + 1 / (1 + k) - (k if q >= 2 else 0)
        if q >= 2:
            gam[2] = -k

        def last(v1):
            v = [None, v1]
            for i in range(1, q + 1):
                pr = mpf(1)
                for x in v[1:]:
                    pr *= x
                w = v[i] + gam[i] - gam[i + 1] - 2 * n / pr
                if i == 1:
                    w -= 2 * m * m * R ** 3 / v1 ** 2
                if w <= 0 and i < q:
                    return mpf(-1), v
                v.append(w)
            return v[-1], v
        lo, hi = mpf(1), mpf(100) * R + 100
        for _ in range(int(mp.prec) + 60):
            h = (lo + hi) / 2
            if last(h)[0] > 0:
                hi = h
            else:
                lo = h
        v = last(hi)[1][1:-1]
        print('    v-p', [mp.nstr(x - y, 4) for x, y in zip(v, p)])
