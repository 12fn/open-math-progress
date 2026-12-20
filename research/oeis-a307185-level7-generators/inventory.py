"""Generate the certificate by cycle-index inversion. Standard Python 3."""
from collections import Counter
from functools import cache
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, prod
from pathlib import Path
import json

N = 7


@cache
def partitions(size, low=1):
    if size == 0:
        return ((),)
    return tuple((i,) + rest for i in range(low, size+1)
                 for rest in partitions(size-i, i))


def z(cycles):
    return prod(i**m * factorial(m) for i, m in Counter(cycles).items())


def join(a, b):
    return tuple(sorted(a + b))


# Sparse polynomials. Keys are (ascending cycle tuple, sink exponent).
def add(p, q, scale=1):
    for key, c in q.items():
        p[key] = p.get(key, 0) + c*scale
        if not p[key]:
            del p[key]


def mul(p, q, cap):
    out = {}
    for (a, s), c in p.items():
        for (b, t), d in q.items():
            if sum(a) + sum(b) <= cap:
                key = join(a, b), s+t
                out[key] = out.get(key, 0) + c*d
    return out


def shift(p, i, cap):
    return {(tuple(i*j for j in a), s*i): c
            for (a, s), c in p.items() if i*sum(a) <= cap}


def trees():
    # T = X1 + (T^2 + T[2])/2. Iterate by height.
    p = {}
    for _ in range(2*N):
        q = {((1,), 0): Q(1)}
        add(q, mul(p, p, 2*N), Q(1, 2))
        add(q, shift(p, 2, 2*N), Q(1, 2))
        p = q
    return p


def mark_inputs(p, i):
    # Average the two kinds of lifts of an i-cycle to incoming ports.
    out = {}
    for (a, s), c in p.items():
        m, n = a.count(i), a.count(2*i)
        if m >= 2:
            b = list(a)
            b.remove(i)
            b.remove(i)
            add(out, {(tuple(b), s): c*i*i*m*(m-1)/2})
        if n:
            b = list(a)
            b.remove(2*i)
            add(out, {(tuple(b), s): c*i*n})
    return out


def networks():
    # Fixed hybrid labels. Only ordinary-leaf cycles have been normalized.
    t = trees()
    table = {(): t}
    for h in range(1, N+1):
        cap = 2*(N-h)
        for a in partitions(h):
            ans = {}
            for r in range(1, len(a)+1):
                for idx in combinations(range(len(a)), r):
                    rest = tuple(x for j, x in enumerate(a) if j not in idx)
                    term = table[rest]
                    for j in idx:
                        term = mark_inputs(term, a[j])
                    for j in idx:
                        i = a[j]
                        choices = shift(t, i, cap)
                        choices[(), i] = Q(1)
                        term = mul(term, choices, cap)
                    add(ans, term, (-1)**(r-1))
            assert all(c > 0 and (c*z(b)).denominator == 1
                       for (b, s), c in ans.items())
            table[a] = ans
    return table


def substitute(table, g, cap):
    # N(P, -G(P)). At every leaf cycle use minus the shifted inventory.
    out = {}
    for a, series in table.items():
        room = cap - sum(a)
        for (b, s), c in series.items():
            if sum(b) > room:
                continue
            term = {(a, s): c * (-1)**len(b) / z(a)}
            for i in b:
                term = mul(term, shift(g, i, room), cap)
            add(out, term)
    return out


def solve(table):
    g = {}
    for degree in range(1, N+1):
        delta = substitute(table, g, degree)
        assert all(sum(a) == degree and 1 <= s <= degree and c > 0
                   for (a, s), c in delta.items())
        add(g, delta)
    assert not substitute(table, g, N)
    return g


def natural(c):
    assert int(c) == c and c >= 0
    return int(c)


def certificate(g):
    rows = []
    for h in range(1, N+1):
        fixed = {}
        counts = [Q(0)]*h
        for a in partitions(h):
            values = [g.get((a, i), 0) for i in range(1, h+1)]
            fixed[','.join(map(str, a))] = [natural(c*z(a)) for c in values]
            counts = [c+d for c, d in zip(counts, values)]
        rows.append(dict(level=h, fixed=fixed, sinks=list(map(natural, counts)),
                         total=natural(sum(counts))))
    return rows


if __name__ == '__main__':
    answer = certificate(solve(networks()))
    for row in answer:
        print(row['level'], row['total'], row['sinks'])
    Path('certificates/counts.json').write_text(json.dumps(answer, indent=2)+'\n')
