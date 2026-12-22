"""The zero-lead-time inventory model: a solver and an exact checker. Standard library only.

A state is (off, i) or (on, i) with i units in stock. A policy is (s, S, t, T) = (s1, S1, s2, S2).
t = T = None means that emergency orders are never used.

The solver works in floating point and only SUGGESTS relative values. The proof is in lower() and
exact_cost(), which use whole numbers and fractions.

Averaging argument. Give every state a bounded value V. For a state x and an allowed action let
    r = (cost rate in x) + sum over events of (event rate) * (event cost + V(next state) - V(x)).
Under the stationary law of any policy the V terms cancel, so the cost of the policy is the average of r.
If r >= g in every state and for every allowed action, every policy costs at least g. If r = g in every state
that a policy can visit, under the actions of that policy, the policy costs exactly g.
"""
from fractions import Fraction as Q
from math import lcm

SCALE = 2**44


def params(*a):
    """lam, mu, nu, h, b, Ko, Ke, co, ce as exact fractions"""
    return tuple(Q(str(x)) for x in a)


def linear(rows):
    """solve a small dense system, rows are augmented"""
    n = len(rows)
    for j in range(n):
        k = max(range(j, n), key=lambda r: abs(rows[r][j]))
        rows[j], rows[k] = rows[k], rows[j]
        d = rows[j][j]
        rows[j] = [x / d for x in rows[j]]
        for r in range(n):
            if r != j and rows[r][j]:
                m = rows[r][j]
                rows[r] = [x - m * y for x, y in zip(rows[r], rows[j])]
    return [r[-1] for r in rows]


def solve(p, L, rec, dem, em):
    """Relative values for fixed actions. rec[i]: regular target when the supplier recovers at stock i.
    dem[i]: regular target when a demand arrives at (on, i). em[i]: emergency target at a disruption.
    None means no order. States (on, i) with i < lo are not visited and get no value.
    One upward pass writes each value as a combination of g and the values at order targets."""
    lam, mu, nu, h, b, Ko, Ke, co, ce = p
    lo = min(i for i in range(1, L + 1) if dem[i] is not None)
    keys = sorted({('on', y) for y in rec + dem if y is not None} | {('off', y) for y in em if y is not None})
    keys = [('g', 0)] + keys
    pos = {k: j for j, k in enumerate(keys)}
    n = len(keys)
    zero = 0 * lam
    F, N = [None] * (L + 1), [None] * (L + 1)

    def add(v, w, m):
        for j in range(n + 1):
            v[j] += m * w[j]

    for i in range(L + 1):                       # last entry: constant term
        f = [zero] * (n + 1)
        f[0], f[n] = f[0] - 1, h * i + (0 if i else lam * b)
        df = nu + (lam if i else 0)
        if i:
            add(f, F[i - 1], lam)
        if rec[i] is not None:
            f[pos['on', rec[i]]] += nu
            f[n] += nu * (Ko + co * (rec[i] - i))
        if i >= lo:
            q = [zero] * (n + 1)
            q[0], q[n] = q[0] - 1, h * i
            if dem[i] is not None:
                q[pos['on', dem[i]]] += lam
                q[n] += lam * (Ko + co * (dem[i] - i + 1))
            else:
                add(q, N[i - 1], lam)
            dn = lam + mu
            if em[i] is not None:
                q[pos['off', em[i]]] += mu
                q[n] += mu * (Ke + ce * (em[i] - i))
                N[i] = [x / dn for x in q]
                if rec[i] is None:
                    add(f, N[i], nu)
                F[i] = [x / df for x in f]
            else:                                # (on, i) and (off, i) refer to each other
                if rec[i] is None:
                    add(f, q, nu / dn)
                    df -= mu * nu / dn
                F[i] = [x / df for x in f]
                add(q, F[i], mu)
                N[i] = [x / dn for x in q]
        else:
            F[i] = [x / df for x in f]
    ref = min(y for m, y in keys if m == 'on')   # normalise the value there to zero
    rows = []
    for m, y in keys[1:]:
        r = list((N if m == 'on' else F)[y])
        r[pos[m, y]] -= 1
        r[n] = -r[n]
        rows.append(r)
    rows.append([zero] * (n + 1))
    rows[-1][pos['on', ref]] = zero + 1
    x = linear(rows) + [zero + 1]
    ev = lambda v: None if v is None else sum(a * c for a, c in zip(v, x))
    return x[0], [ev(v) for v in F], [ev(v) for v in N]


def tail_min(v, c):
    """best[i] = least v[y] + c*y over y > i, with its y"""
    best, m = [None] * len(v), None
    for i in range(len(v) - 1, -1, -1):
        best[i] = m
        if v[i] is not None and (m is None or v[i] + c * i < m[0]):
            m = (v[i] + c * i, i)
    return best


def suggest(p, s, S, L, tmax=None):
    """floating-point policy iteration over all emergency actions, for a fixed regular pair (s, S)"""
    p = tuple(map(float, p))
    Ke, ce = p[6], p[8]
    rec = [S if i <= s else None for i in range(L + 1)]
    dem = [S if i == s + 1 else None for i in range(L + 1)]
    em = [None] * (L + 1)
    for _ in range(60):
        g, F, N = solve(p, L, rec, dem, em)
        best, new = tail_min(F, ce), list(em)
        for i in range(s + 1, L + 1):
            if tmax is not None and i > tmax:
                continue
            old = F[i] if em[i] is None else F[em[i]] + Ke + ce * (em[i] - i)
            order = best[i][0] + Ke - ce * i if best[i] else old
            if min(order, F[i]) < old - 1e-10 * max(1, abs(old)):
                new[i] = best[i][1] if order < F[i] else None
        if new == em:
            break
        em = new
    return g, F, N, em


def integers(p, F, N, SCALE=SCALE):
    lam, mu, nu, h, b, Ko, Ke, co, ce = p
    D = lcm(*(x.denominator for x in (lam, mu, nu)))
    E = lcm(*(x.denominator for x in (h, b, Ko, Ke, co, ce)))
    r = [int(x * D) for x in (lam, mu, nu)] + [int(x * E) * SCALE for x in (h, b, Ko, Ke, co, ce)]
    toint = lambda v: None if v is None else round(Q(v) * E * SCALE)
    return r, [toint(v) for v in F], [toint(v) for v in N], D, D * E * SCALE


def lower(p, s, S, L, F, N, tail=True, tmax=None, scale=SCALE):
    """PROOF STEP. A lower bound for the cost of every policy with this (s, S), from any values F, N.
    Every emergency target y >= i is allowed at every stock i > s, also y > L. Values stay constant above L.
    tail=False: only stocks up to L = S and targets y <= S (the case S2 <= S1).
    tmax: no emergency order above that stock. scale: values are rounded to multiples of 1/scale."""
    (lam, mu, nu, h, b, Ko, Ke, co, ce), F, N, D, unit = integers(p, F, N, scale)
    assert 0 <= s < S <= L and (tail and L > s + 1 or L == S)
    best, out = tail_min(F, ce), []
    for i in range(L + 1):
        r = h * D * i + (lam * (F[i - 1] - F[i]) if i else lam * b)
        out.append(r + nu * ((N[S] + Ko + co * (S - i) if i <= s else N[i]) - F[i]))
        if i > s:
            after = N[S] + Ko + co * (S - s) if i == s + 1 else N[i - 1]
            e = F[i]
            if best[i] and (tmax is None or i <= tmax):
                e = min(e, best[i][0] + Ke - ce * i)
            out.append(h * D * i + lam * (after - N[i]) + mu * (e - N[i]))
    if tail:                                     # all stocks above L: nothing changes but the holding cost
        out += [h * D * (L + 1) + nu * (N[L] - F[L]), h * D * (L + 1) + mu * (F[L] - N[L])]
    return Q(min(out), unit)


def exact_cost(p, s, S, t, T):
    """PROOF STEP. The exact cost of one policy: solve in fractions, then check r = g in every state."""
    lam, mu, nu, h, b, Ko, Ke, co, ce = p
    L = max(S, T or 0)
    rec = [S if i <= s else None for i in range(L + 1)]
    dem = [S if i == s + 1 else None for i in range(L + 1)]
    em = [T if t is not None and s < i <= t and i < T else None for i in range(L + 1)]
    g, F, N = solve(p, L, rec, dem, em)
    for i in range(L + 1):
        r = h * i + (lam * (F[i - 1] - F[i]) if i else lam * b)
        assert r + nu * ((N[S] + Ko + co * (S - i) if i <= s else N[i]) - F[i]) == g
        if i > s:
            after = N[S] + Ko + co * (S - s) if i == s + 1 else N[i - 1]
            e = F[i] if em[i] is None else F[T] + Ke + ce * (T - i)
            assert h * i + lam * (after - N[i]) + mu * (e - N[i]) == g
    return g


def sharp_lower(p, s, S, L, scale=None):
    """lower() from values computed in fractions, without any rounding unless a scale is given.
    If the emergency actions found are optimal, this IS the least cost for (s, S)."""
    em = suggest(p, s, S, L)[3]
    rec = [S if i <= s else None for i in range(L + 1)]
    dem = [S if i == s + 1 else None for i in range(L + 1)]
    g, F, N = solve(p, L, rec, dem, em)
    return lower(p, s, S, L, F, N, scale=scale or lcm(*(x.denominator for x in F + [y for y in N if y is not None])))


def threshold(s, em):
    """read (t, T) off an action list, or None if it is not of that form"""
    on = [i for i, y in enumerate(em) if y is not None]
    if not on:
        return None, None
    ok = on == list(range(s + 1, on[-1] + 1)) and len({em[i] for i in on}) == 1
    return (on[-1], em[on[0]]) if ok else 'other'


def best(p, S, L, case='joint', smin=0):
    """Bracket for F(S): returns (lower bound, exact cost of the best policy found, that policy).
    case: 'joint' (all of (P)), 'le' (S2 <= S1), 't<=S' (s2 <= S1)."""
    lows, win = [], None
    for s in range(smin, S):
        levels = [S] if case == 'le' else [max(L, S + 4) + k for k in (0, 8, 16, 28, 40, 60, 90, 130, 190, 260)]
        tmax = S if case == 't<=S' else None
        top = None
        for M in levels:                         # any level gives a valid bound, keep the best
            g, F, N, em = suggest(p, s, S, M, tmax)
            v = lower(p, s, S, M, F, N, case != 'le', tmax)
            top = v if top is None else max(top, v)
            if v > Q(g) - Q(1, 10**7) or win and v > win[0]:
                break                            # sharp, or s is already beaten
        lows.append(top)
        if win is None or g < win[0]:
            win = (g, s, threshold(s, em))
    _, s, tT = win
    assert tT != 'other', (S, 'not a threshold rule')
    c = exact_cost(p, s, S, *tT)
    assert min(lows) <= c
    return min(lows), c, (s, S) + tT


def relaxed_lower(p, R, L):
    """PROOF STEP for the safe rule: a lower bound for every policy with S1 >= R, for all such S1 at once.
    Easier problem: at a demand or a recovery in the on mode one may order from stock j to any y >= max(R, j+1),
    one must order at stock 0, and any emergency target is allowed."""
    fp = tuple(map(float, p))
    lam, mu, nu, h, b, Ko, Ke, co, ce = fp
    rec, dem, em = [None] * (L + 1), [None] * (L + 1), [None] * (L + 1)
    rec[0] = dem[1] = R

    def orders(N):                               # best regular order from stock j, or None
        t, out = tail_min(N, co if N is not Ni else Ico), []
        for j in range(L + 1):
            out.append(t[max(j, R - 1)] if max(j, R - 1) <= L else None)
        return out

    Ni = Ico = None
    for _ in range(300):
        g, F, N = solve(fp, L, rec, dem, em)
        o, e, change = orders(N), tail_min(F, ce), False
        tol = 1e-10 * max(1, max(map(abs, F)))
        for i in range(L + 1):
            for acts, j, stay in ((rec, i, N[i]), (dem, i - 1, N[i - 1] if i > 1 else None)):
                if j < 0 or o[j] is None or (acts is dem and i == 0):
                    continue
                order = o[j][0] + Ko - co * j
                old = stay if acts[i] is None else N[acts[i]] + Ko + co * (acts[i] - j)
                if j and stay < min(order, old - tol):
                    acts[i], change = None, True
                elif order < old - tol:
                    acts[i], change = o[j][1], True
            if i and e[i]:
                order = e[i][0] + Ke - ce * i
                old = F[i] if em[i] is None else F[em[i]] + Ke + ce * (em[i] - i)
                if min(order, F[i]) < old - tol:
                    em[i], change = (e[i][1] if order < F[i] else None), True
        if not change:
            break
    (lam, mu, nu, h, b, Ko, Ke, co, ce), F, N, D, unit = integers(p, F, N)
    Ni, Ico = N, co
    o, e, out = orders(N), tail_min(F, ce), []
    assert R <= L
    for i in range(L + 1):
        def go(j):
            c = ([N[j]] if j else []) + ([o[j][0] + Ko - co * j] if o[j] else [])
            return min(c)
        r = h * D * i + (lam * (F[i - 1] - F[i]) if i else lam * b)
        out.append(r + nu * (go(i) - F[i]))
        if i:
            em_best = min([F[i]] + ([e[i][0] + Ke - ce * i] if e[i] else []))
            out.append(h * D * i + lam * (go(i - 1) - N[i]) + mu * (em_best - N[i]))
    out += [h * D * (L + 1) + nu * (N[L] - F[L]), h * D * (L + 1) + mu * (F[L] - N[L])]
    return Q(min(out), unit)
