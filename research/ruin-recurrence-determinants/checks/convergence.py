"""Checks for convergence.md, written by the session that built the page.

Shares no code with the referee's programs. The survival chain is built from
pairs of claims. Hitting probabilities come from a separate linear system and
are compared with the determinant recipe. Exact fractions, except where a line
says "decimal". Standard library only.
"""
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from random import Random

rnd = Random(71)
count = {}


def ok(name, condition):
    if not condition:
        raise SystemExit('FAILED: ' + name)
    count[name] = count.get(name, 0) + 1


def gauss(a, b):
    """Solve a z = b exactly. Return the solution and det a."""
    m = [list(r) + [t] for r, t in zip(a, b)]
    n, d = len(m), Q(1)
    for k in range(n):
        i = next((i for i in range(k, n) if m[i][k]), None)
        if i is None:
            raise SystemExit('FAILED: singular matrix')
        if i != k:
            m[k], m[i] = m[i], m[k]
            d = -d
        d *= m[k][k]
        m[k] = [t / m[k][k] for t in m[k]]
        for i in range(n):
            if i != k and m[i][k]:
                f = m[i][k]
                m[i] = [s - f * t for s, t in zip(m[i], m[k])]
    return [r[-1] for r in m], d


def law(first, length):
    """Random law whose smallest value is first."""
    w = [0] * first + [rnd.randint(1, 9)]
    w += [rnd.choice([0, 0, 1, 2, 5, 40]) for _ in range(length)]
    return [Q(t, sum(w)) for t in w]


def moves(x, y, u):
    """Reserve after one cycle from reserve u, ruined paths left out."""
    out = {}
    for i, a in enumerate(x):
        if u + 2 - i <= 0:
            continue
        for k, b in enumerate(y):
            v = u + 4 - i - k if y != [1] else u + 2 - i
            if v > 0 and a * b:
                out[v] = out.get(v, 0) + a * b
    return out


def rows_from_chain(x, y, d, size, first=0):
    """Solve the one-cycle equation for its largest destination."""
    v = {first + i: [Q(i == j) for j in range(d)] for i in range(d)}
    for u in range(first, size - d):
        p = moves(x, y, u)
        ok('largest destination is u+d', max(p) == u + d)
        v[u + d] = [(v[u][j] - sum(w * v[t][j] for t, w in p.items() if t != u + d)) / p[u + d]
                    for j in range(d)]
    return v


def printed_full_rows(x, y, m, size):
    """Thesis systems (4), (6), (8), (9) from the printed recursions."""
    X = lambda i: x[i] if 0 <= i < len(x) else Q(0)
    Y = lambda i: y[i] if 0 <= i < len(y) else Q(0)
    s = [sum(X(i) * Y(k - i) for i in range(k + 1)) for k in range(size + 4)]
    if m < 3:                      # Conjectures 1, 2, 3 of the thesis
        d = 4 - m
        v = {i: [Q(i == j) for j in range(d)] for i in range(d)}
        for n in range(d, size):
            r = [v[n - d][j] - sum(s[n + m - k] * v[k][j] for k in range(1, n)) for j in range(d)]
            r[1] += X(n + m - 1) * Y(0) + X(n + m - 2) * Y(1)
            if m < 2:
                r[2] += X(n + m - 2) * Y(0)
            v[n] = [t / s[m] for t in r]
        return v
    v = {1: [Q(1), Q(0)], 2: [Q(0), Q(1)]}      # Conjecture 4
    for n in range(3, size):
        r = [v[n - 2][j] - sum(s[n + 2 - k] * v[k][j] for k in range(1, n)) for j in (0, 1)]
        r[0] += X(n + 1) * Y(0) + X(n) * Y(1)
        r[1] += X(n) * Y(0)
        v[n] = [t / s[2] for t in r]
    return v


def hitting(x, y, n, first=0):
    """P(reserve reaches n or more at the end of a cycle, before ruin)."""
    a, b = [], []
    for u in range(first, n):
        p = moves(x, y, u)
        a.append([Q(u == t) - p.get(t, 0) for t in range(first, n)])
        b.append(sum(w for t, w in p.items() if t >= n))
    z, _ = gauss(a, b)
    return {first + i: t for i, t in enumerate(z)}


def full_systems(size=15):
    kinds = {
        'homogeneous': lambda: (law(0, 5), [1], 2, 0, None),
        'thesis 1': lambda: (law(0, 4), law(0, 4), 4, 0, 0),
        'thesis 2, Y minimum 1': lambda: (law(0, 4), law(1, 4), 3, 0, 1),
        'thesis 2, X minimum 1': lambda: (law(1, 4), law(0, 4), 3, 0, 1),
        'thesis 3, both minimum 1': lambda: (law(1, 4), law(1, 4), 2, 0, 2),
        'thesis 3, Y minimum 2': lambda: (law(0, 4), law(2, 4), 2, 0, 2),
        'thesis 4, X minimum 2': lambda: (law(2, 4), law(0, 4), 2, 1, 3)}
    for name, make in kinds.items():
        heavy = 0
        for _ in range(25):
            x, y, d, first, m = make()
            mean = sum(i * t for i, t in enumerate(x)) + sum(i * t for i, t in enumerate(y))
            heavy += mean >= (2 if y == [1] else 4)
            v = rows_from_chain(x, y, d, size + d, first)
            if m is not None:
                w = printed_full_rows(x, y, m, size + d)
                ok(name + ': chain rows = printed rows', all(v[k] == w[k] for k in v))
            old, prev = None, Q(1)
            for n in range(first, size):
                z, det = gauss([v[n + i] for i in range(d)], [1] * d)
                signed = det * (-1) ** ((d - 1) * (n - first))
                ok(name + ': sign and growth', signed >= prev and (n > first or signed == 1))
                prev = signed
                if d == 2 and first == 0:
                    a, b = v[n], v[n + 1]
                    ok(name + ': quotient formulas',
                       z == [(b[1] - a[1]) / det, (a[0] - b[0]) / det])
                ok(name + ': between 0 and 1', all(0 <= t <= 1 for t in z))
                ok(name + ': nonincreasing in n', old is None or all(s <= t for s, t in zip(z, old)))
                old = z
                if n > first and n % 3 == 0:
                    h = hitting(x, y, n, first)
                    ok(name + ': recipe = hitting probability',
                       all(h[u] == sum(p * q for p, q in zip(v[u], z)) for u in h))
        ok(name + ': some laws beyond the mean condition', heavy > 0)


def differences():
    """A2. The survival probability is known up to a factor 1 - 10^-6."""
    done = {0: 0, 1: 0}
    while min(done.values()) < 12:
        m = rnd.choice([0, 1])
        x, y = law(0, 3), law(0, 3)
        if m:
            x = [Q(0)] + x if rnd.random() < .5 else x
            y = y if x[0] == 0 else [Q(0)] + y
        ES = sum(i * t for i, t in enumerate(x)) + sum(i * t for i, t in enumerate(y))
        if ES >= Q(5, 2) or done[m] >= 12:
            continue
        done[m] += 1
        d, far = 4 - m, 46
        px = lambda i: x[i] if i < len(x) else Q(0)
        py = lambda i: y[i] if i < len(y) else Q(0)
        s0, s1 = px(0) * py(0), px(0) * py(1) + px(1) * py(0)
        s2 = px(0) * py(2) + px(1) * py(1) + px(2) * py(0)
        tail = lambda t: sum(x[t + 1:], Q(0))
        ell = [Q(1), s0 + s1 + s2 + tail(2) * py(0) + tail(1) * py(1), s0 + s1 + tail(1) * py(0), s0][:d]
        # Enclosure hit(u)(1-slack) <= phi(u) <= hit(u), where hit(u) is the
        # probability of reaching level far before ruin. If 0 < t < 1 and
        # E t^(4-X-Y) <= 1, then t^reserve (times E t^(2-Y) >= t^2 between the
        # two claims) is a supermartingale, so ruin from level far or more has
        # probability at most t^(far-2).
        gen = lambda p, t: sum(q / t ** i for i, q in enumerate(p))
        t = next((t for t in (Q(k, 20) for k in range(1, 20))
                  if t ** 4 * gen(x, t) * gen(y, t) <= 1), None)
        if t is None or t ** (far - 2) > Q(1, 10 ** 6):
            done[m] -= 1
            continue
        up = hitting(x, y, far)
        slack = t ** (far - 2)
        c = 4 - ES
        for n in range(0, 11):
            v = [[Q(i == j) for j in range(d)] for i in range(d - 1)]
            v.append([-e / ell[-1] for e in ell[:-1]] + [1 / ell[-1]])
            for u in range(n + 1):
                p = moves(x, y, u)
                v.append([(v[u][j] - sum(w * v[k][j] for k, w in p.items() if k != u + d)) / p[u + d]
                          for j in range(d)])
            a = [[v[n + i][j] - v[n][j] for j in range(d - 1)] for i in range(1, d)]
            z, _ = gauss(a, [-c * (v[n + i][-1] - v[n][-1]) for i in range(1, d)])
            z.append(c)
            gap = up[n + d - 1] - up[n] * (1 - slack)  # phi(n+d-1)-phi(n), rounded up
            for u in range(n + d):
                f = sum(p * q for p, q in zip(v[u], z))
                ok(f'(8)/(9), least total {m}: error bound',
                   f - up[u] <= gap and up[u] * (1 - slack) - f <= gap)
            ok(f'(8)/(9), least total {m}: balance equation',
               sum(e * sum(p * q for p, q in zip(v[i], z)) for i, e in enumerate(ell)) == c)


def closed(root, h0, mean):
    """C1. The two limits from the negative root of H(s) = s^2."""
    a = -1 / root
    return a * (2 - mean) / (1 + a), (2 - mean) / (h0 * (1 + a))


def infinite_variance(top=400):
    """H(s) = s + (1-s)^(3/2)/2. Mean 1, second moment infinite."""
    c, h = Q(1), []
    for k in range(top + 2):
        h.append(c / 2 + (k == 1))
        c *= (k - Q(3, 2)) / (k + 1)
    ok('infinite variance: masses positive, partial sums below 1', min(h) > 0 and sum(h) < 1)
    getcontext().prec = 500
    h = [Decimal(t.numerator) / t.denominator for t in h]
    cols = [[Decimal(1), Decimal(0)], [Decimal(0), Decimal(1)]]
    for n in range(2, top + 2):
        for q in cols:
            q.append((q[n - 2] - sum(h[n - i] * q[i] for i in range(1, n))) / h[0])
    x, y = cols
    lo, hi = -1.0, 0.0
    for _ in range(80):
        r = (lo + hi) / 2
        lo, hi = (lo, r) if r + (1 - r) ** 1.5 / 2 - r * r > 0 else (r, hi)
    limit = closed(r, .5, 1)
    print('Infinite variance (decimal), limits %.5f %.5f' % limit)
    old = (1, 1)
    for n in range(top + 1):
        D = x[n] * y[n + 1] - y[n] * x[n + 1]
        z = (float((y[n + 1] - y[n]) / D), float((x[n] - x[n + 1]) / D))
        ok('infinite variance: decreasing, above the limit (decimal)',
           all(p >= q > t for p, q, t in zip(old, z, limit)) and (-1) ** n * D >= 1)
        old = z
        if n in (10, 50, 200, 400):
            print('  n=%d: %.5f %.5f' % (n, *z))


def example_one(top=150):
    """Seasonal Example 1: Poisson claims with means 1 and 2, system (8)."""
    getcontext().prec = 700
    def poisson(mean):
        p = [(-Decimal(mean)).exp()]
        for k in range(1, top + 8):
            p.append(p[-1] * mean / k)
        return p
    x, y = poisson(1), poisson(2)
    s = [sum(x[i] * y[k - i] for i in range(k + 1)) for k in range(top + 8)]
    t1, t2 = 1 - sum(x[:2]), 1 - sum(x[:3])
    A, L = sum(s[:3]) + t2 * y[0] + t1 * y[1], sum(s[:2]) + t1 * y[0]
    v = [[Decimal(i == j) for j in range(4)] for i in range(3)]
    v.append([-1 / s[0], -A / s[0], -L / s[0], 1 / s[0]])
    for n in range(4, top + 4):
        r = [v[n - 4][j] - sum(s[n - k] * v[k][j] for k in range(1, n)) for j in range(4)]
        r[1] += x[n - 1] * y[0] + x[n - 2] * y[1]
        r[2] += x[n - 2] * y[0]
        v.append([t / s[0] for t in r])
    det = lambda p, q, r: (p[0] * (q[1] * r[2] - q[2] * r[1]) - p[1] * (q[0] * r[2] - q[2] * r[0])
                           + p[2] * (q[0] * r[1] - q[1] * r[0]))
    old = 1
    for n in range(top + 1):
        a = [[v[n + i][j] - v[n][j] for j in range(4)] for i in (1, 2, 3)]
        D = det(*[r[:3] for r in a])
        ok('Example 1: corrected sign and growth (decimal)', (-1) ** (n + 1) * D >= old)
        old = abs(D)
        if n in (0, 1, 2, top):
            print('Example 1 (decimal), n=%d: determinant %.5g' % (n, D))
    z = []
    for j in range(3):
        b = [[-r[3] if i == j else r[i] for i in range(3)] for r in a]
        z.append('%.3f' % (det(*b) / D))         # 4 - E(X+Y) = 1
    print('Example 1 (decimal), n=150: values', *z)
    ok('Example 1: Table 1 values', z == ['0.442', '0.650', '0.790'])


def premium(kmax=6):
    """System (17) of the 2020 paper, premium 3 to kmax."""
    for k in range(3, kmax + 1):
        for _ in range(20):
            h = law(0, 7)
            H = [sum(h[:i + 1]) for i in range(k)]
            v = [[Q(i == j) for j in range(k - 1)] for i in range(k - 1)]
            v.append([-1 / h[0]] + [-H[k - 1 - i] / h[0] for i in range(1, k - 1)])
            g = lambda i: h[i] if i < len(h) else 0
            # Add the recurrence over all u. The coefficient of phi(j) that is left over is l_j.
            ok('2020 paper: last initial row is the balance equation',
               [-t * h[0] for t in v[-1]] == [1] + [1 - sum(g(u + k - j) for u in range(len(h)))
                                                    for j in range(1, k - 1)])
            for n in range(k, 14 + k):
                v.append([(v[n - k][j] - sum(g(n - i) * v[i][j] for i in range(1, n))) / h[0]
                          for j in range(k - 1)])
            old = 1
            for n in range(14):
                _, D = gauss([[p - q for p, q in zip(v[n + i], v[n])] for i in range(1, k)], [0] * (k - 1))
                D *= (-1) ** ((k - 1) * (n + 1))
                ok('2020 paper, matrix (17): sign and growth', D >= old)
                old = D


def worked_example():
    """README: claims 0 or 3, each with probability 1/2, premium 2."""
    x, y = [Q(1), Q(0)], [Q(0), Q(1)]
    h = [Q(1, 2), Q(0), Q(0), Q(1, 2)]
    for n in range(2, 32):
        for q in (x, y):
            q.append((q[n - 2] - sum(h[n - i] * q[i] for i in range(max(1, n - 3), n))) / h[0])
    print('Worked example, limits %.4f %.4f' % ((5 ** .5 - 1) / 4, (3 - 5 ** .5) / 2))
    dets = []
    for n in range(31):
        dets.append(x[n] * y[n + 1] - y[n] * x[n + 1])
        a, b = (y[n + 1] - y[n]) / dets[n], (x[n] - x[n + 1]) / dets[n]
        if n in (0, 1, 2, 3, 4, 10, 30):
            print('  n=%d: determinant %d, values %s = %.4f, %s = %.4f' % (n, dets[n], a, a, b, b))
    ok('worked example: first determinants', dets[:5] == [1, -2, 4, -8, 14])
    # H(s) = (1+s^3)/2 = s^2 has the root (1-sqrt 5)/2.
    ok('worked example: closed formula of C1 (decimal)',
       all(abs(p - q) < 1e-6 for p, q in zip((a, b), closed((1 - 5 ** .5) / 2, .5, 1.5))))


if __name__ == '__main__':
    worked_example()
    full_systems()
    differences()
    premium()
    infinite_variance()
    example_one()
    for name, n in count.items():
        print(f'{n:6d} passed  {name}')
