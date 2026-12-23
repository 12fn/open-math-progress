"""Lemma 1 on random small instances, orders and cyclic choices.   python3 lemma1.py [--altered]
Slot lengths are bracketed with 50-digit decimals.  --altered forgets to reverse the order; the statement is then false."""
import itertools
import random
import sys
from decimal import Decimal as D, getcontext

altered = sys.argv[1:] == ["--altered"]
if len(sys.argv) != 1 and not altered:
    print("usage: python3 lemma1.py [--altered]", file=sys.stderr)
    sys.exit(64)
getcontext().prec = 50
LN2 = D(2).ln()
L = 1 / (2 * LN2 - 1)


def slot(p, B, C, t):                           # shortest slot after harvesting for a time t, relative error below 1e-30
    def enough(s):
        return s * (1 + min(D(1), (B + C * (t + s)) / s)).ln() >= p * LN2 * (1 - D(10) ** -45)
    lo, hi = D(p), D(2 * p)
    if enough(lo):
        return lo
    assert enough(hi)
    while hi - lo > D(10) ** -30:
        m = (lo + hi) / 2
        if enough(m):
            hi = m
        else:
            lo = m
    return hi


rng = random.Random(4)
seen = {"order": 0, "cyclic": 0}
extreme = [D(0), D(0)]
for trial in range(60):
    n = rng.choice([2, 3, 3, 4]) if trial else 3
    p = [rng.randint(1, 6) for _ in range(n)]
    w = [rng.randint(1, 5) for _ in range(n)]
    Q, V = sum(p), sum(w)
    d = [rng.randint(0, Q) for _ in range(n)]
    e = 1 / D(60 * V * V * Q * Q)
    A = e * V * Q
    C = [e * v for v in w]
    B = [p[i] - C[i] * (Q - d[i] + p[i]) for i in range(n)]
    assert min(B) > 0
    pairs = list(itertools.combinations(range(n), 2))
    choices = list(itertools.product((0, 1), repeat=len(pairs)))
    if n == 4:
        choices = rng.sample(choices, 12)
    best = []
    for c in choices:
        before = [[] for _ in range(n)]         # before[i]: users j with a_ji = 1
        for (i, j), v in zip(pairs, c):
            before[j if v else i].append(i if v else j)
        cyclic = sorted(map(len, before)) != list(range(n))
        q = [sum(p[j] for j in before[i]) for i in range(n)]
        T = sum(w[i] * max(0, (q[i] + p[i] if altered else Q - q[i]) - d[i]) for i in range(n))
        if cyclic:                              # a feasible point: slots found from the planned times q_i, then harvesting only longer
            s = [slot(p[i], B[i], C[i], q[i]) for i in range(n)]
        else:                                   # the best schedule for this order: start at 0, always the shortest slot
            s = [D(0)] * n
            for i in sorted(range(n), key=lambda i: len(before[i])):
                s[i] = slot(p[i], B[i], C[i], sum((s[j] for j in before[i]), D(0)))
        for i in range(n):                      # feasibility, straight from (3b) and (3c)
            t = sum((s[j] for j in before[i]), D(0))
            P = min(D(1), (B[i] + C[i] * (t + s[i])) / s[i])
            assert s[i] * (1 + P).ln() / LN2 >= p[i] - D(10) ** -25
        h = (sum(s) - Q) - L * e * T
        if not (abs(h) <= 52 * A * A and 52 * A * A < L * e / 2):
            print("FAIL: Lemma 1 without the reversal: p", p, "w", w, "d", d, "scaled error", round(h / (L * e), 3))
            sys.exit(1)
        r = h / (L * e)
        extreme = [min(extreme[0], r), max(extreme[1], r)]
        seen["cyclic" if cyclic else "order"] += 1
        if not cyclic:
            best.append((sum(s), T))
    if n < 4:
        assert min(best)[1] == min(T for _, T in best)      # a shortest order is a best tardiness order
    # points with waiting and slack never beat the lower bound of the lemma
    for _ in range(5):
        o = rng.sample(range(n), n)
        t = wait = A * D(rng.random()) * rng.choice([0, 1, 5])
        T = done = 0
        for i in o:
            s_i = slot(p[i], B[i], C[i], t) + A * D(rng.random()) * rng.choice([0, 0, 1])
            T += w[i] * max(0, (Q - done) - d[i])
            done += p[i]
            t += s_i
        if not altered:
            assert t - Q >= L * e * T - 52 * A * A
print(f"Lemma 1: {seen['order']} orders and {seen['cyclic']} cyclic choices, scaled error between "
      f"{float(extreme[0]):.4f} and {float(extreme[1]):.4f}, allowed 52/155 = 0.3355")
assert seen["cyclic"] >= 20
