"""Exponential regular lead time: the stopping rule fails at one row of the paper's Table 10.

Model (Table 3 of the paper). When stock in the on mode falls to s1, a regular order of S1 - s1 units is placed.
It arrives at rate ell, and only while the supplier is on. No emergency order is placed while it is outstanding.
Floating point only suggests values. Every bound printed is a least or largest residual in whole numbers.
"""
from fractions import Fraction as Q
from math import lcm
from model import linear, tail_min, params

UNIT = 2**44
LAM, MU, NU, H, B, KO, KE, CO, CE = PAR = params(5, 1, 4, 1, 100, 10, 30, 5, 5)
ELL = Q(1)


def solve(s, S, L, em):
    """floating-point relative values; em[i] is an emergency target or None"""
    lam, mu, nu, h, b, Ko, Ke, co, ce = map(float, PAR)
    ell, d = float(ELL), S - s
    on = list(range(d, S + 1))                                   # stock after an arrival: i + d for i <= s
    off = sorted({y for y in em if y is not None})
    keys = [('on', y) for y in on] + [('off', y) for y in off]
    pos = {k: j + 1 for j, k in enumerate(keys)}
    n = len(keys) + 1
    F, N = [], []
    for i in range(L + 1):
        f, q = [0.0] * (n + 1), [0.0] * (n + 1)
        f[0] = q[0] = -1.0
        f[n] = q[n] = h * i + (0 if i else lam * b)
        df, dn = nu, mu
        if i:
            df, dn = df + lam, dn + lam
            f = [x + lam * y for x, y in zip(f, F[-1])]
            q = [x + lam * y for x, y in zip(q, N[-1])]
        if i <= s:
            dn += ell
            q[pos['on', i + d]] += ell
            q[n] += ell * (Ko + co * d)
        if em[i] is not None:
            q[pos['off', em[i]]] += mu
            q[n] += mu * (Ke + ce * (em[i] - i))
            q = [x / dn for x in q]
        else:                                                    # (on, i) and (off, i) refer to each other
            m = dn - mu * nu / df
            q = [(x + mu * y / df) / m for x, y in zip(q, f)]
        N.append(q)
        F.append([(x + nu * y) / df for x, y in zip(f, q)])
    rows = []
    for m, y in keys:
        r = list((N if m == 'on' else F)[y])
        r[pos[m, y]] -= 1
        r[n] = -r[n]
        rows.append(r)
    rows.append([0.0] * (n + 1))
    rows[-1][pos['on', S]] = 1.0
    x = linear(rows) + [1.0]
    ev = lambda v: sum(a * c for a, c in zip(v, x))
    return x[0], [ev(v) for v in F], [ev(v) for v in N]


def improve(s, S, L):
    """policy iteration over all emergency actions"""
    Ke, ce = float(KE), float(CE)
    em = [None] * (L + 1)
    for _ in range(60):
        g, F, N = solve(s, S, L, em)
        best, new = tail_min(F, ce), list(em)
        for i in range(s + 1, L + 1):
            old = F[i] if em[i] is None else F[em[i]] + Ke + ce * (em[i] - i)
            order = best[i][0] + Ke - ce * i if best[i] else old
            if min(order, F[i]) < old - 1e-9:
                new[i] = best[i][1] if order < F[i] else None
        if new == em:
            break
        em = new
    return F, N


def residuals(s, S, L, F, N, em=None):
    """whole-number residuals. em=None: best action at every stock > s, with a constant tail above L."""
    D = lcm(*(x.denominator for x in PAR + (ELL,)))
    lam, mu, nu, h, b, Ko, Ke, co, ce, ell = [int(x * D) for x in PAR + (ELL,)]
    F = [round(Q(v) * UNIT) * D for v in F]                      # values and charges in units of 1/(D*UNIT)
    N = [round(Q(v) * UNIT) * D for v in N]
    h, b, Ko, Ke, co, ce = [x * UNIT for x in (h, b, Ko, Ke, co, ce)]
    best, out = tail_min(F, ce), []
    for i in range(L + 1):
        fall = lambda V: lam * (V[i - 1] - V[i]) if i else lam * b
        out.append(D * h * i + fall(F) + nu * (N[i] - F[i]))
        e = F[i]
        if i > s and em is None and best[i]:
            e = min(e, best[i][0] + Ke - ce * i)
        if em is not None and em[i] is not None:
            e = F[em[i]] + Ke + ce * (em[i] - i)
        r = D * h * i + fall(N) + mu * (e - N[i])
        if i <= s:
            r += ell * (N[i + S - s] + Ko + co * (S - s) - N[i])
        out.append(r)
    if em is None:
        out += [D * h * (L + 1) + nu * (N[L] - F[L]), D * h * (L + 1) + mu * (F[L] - N[L])]
    return out, D * D * UNIT


def low(s, S, goal):
    """Every policy with this (s, S), and any emergency rule, costs at least this.
    Any values give a valid bound. Shrinking them (w < 1) helps when S - s = 1: there the regular orders cannot
    keep up with demand, costs are above 400, and the unshrunk values grow very fast with the stock."""
    top = None
    for L in (S + 6, S + 14, S + 25, S + 40, S + 90):
        F, N = improve(s, S, L)
        for w in (1.0, 0.3):
            out, unit = residuals(s, S, L, [w * x for x in F], [w * x for x in N])
            v = Q(min(out), unit)
            top = v if top is None else max(top, v)
            if top > goal:
                return top
    return top


def high(s, S, t=None, T=None):
    """this policy costs at most this"""
    L = max(S, T or 0)
    em = [T if t is not None and s < i <= t else None for i in range(L + 1)]
    _, F, N = solve(s, S, L, em)
    out, unit = residuals(s, S, L, F, N, em)
    return Q(max(out), unit)


if __name__ == '__main__':
    up, good = high(0, 35, 18, 35), high(22, 41)
    print('policy (0,35,18,35) costs at most %.7f' % up)
    print('policy (22,41), no emergency orders, costs at most %.7f' % good)
    assert good < Q('60.0197468') + Q(1, 10**7)
    next_level = min(low(s, 36, up) for s in range(36))
    print('F(36) is at least %.7f' % next_level)
    assert next_level > up
    before = min(low(s, S, good) for S in range(1, 36) for s in range(S))
    print('F(1), ..., F(35) are all at least %.7f' % before)
    assert before > good
    print('PASS: the rule stops at 35 or earlier, and every cost up to there exceeds that of (22,41)')
