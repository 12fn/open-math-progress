"""Tests for the paper. Exact rational arithmetic, except for part 6. These are tests, not a proof.

Notation: S_n walk, I_n = min(S_0..S_n), M_n = max(S_0..S_n), g(u) = E(X-u)^+,
          e = P(I_n > -b), a = P(I_n >= -b), p = P(M_n >= 4b)."""
import os, random, sys
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import walk

def stay(law, D, n, lo, hi):
    """P(lo < S_j < hi for all j <= n); None means no barrier. law: list of (value, weight), D the sum of the weights."""
    v = {0: 1}
    for _ in range(n):
        w = {}
        for s, m in v.items():
            for x, q in law:
                t = s + x
                if (lo is None or t > lo) and (hi is None or t < hi): w[t] = w.get(t, 0) + m * q
        v = w
    return Fr(sum(v.values()), D ** n)

def laws():
    rng = random.Random(1)
    L = [[(-1, v), (v, 1)] for v in (3, 5, 8, 20, 60, 200, 1000)] + [[(-1, v), (0, v), (v, 1)] for v in (20, 100, 500)]
    L.append([(-1, 900), (-30, 10), (60, 10), (600, 1)])
    for _ in range(30):                                   # random laws; one more atom makes the mean zero
        d = {}
        for x, q in [(rng.randint(-12, 40), rng.randint(1, 9)) for _ in range(3)]: d[x] = d.get(x, 0) + q
        m = sum(x * q for x, q in d.items())
        if m: d[-1 if m > 0 else 1] = d.get(-1 if m > 0 else 1, 0) + abs(m)
        if len(d) > 1: L.append(sorted(d.items()))
    for l in L: assert sum(x * q for x, q in l) == 0
    return L

def quantities(law, n, b):
    D = sum(q for _, q in law)
    return dict(law=law, n=n, b=b, D=D, p=1 - stay(law, D, n, None, 4 * b), e=stay(law, D, n, -b, None),
                a=stay(law, D, n, -b - 1, None), low=stay(law, D, 8 * n, -3 * b, None) if n <= 6 else None)
def g(c, u): return Fr(sum(q * max(x - u, 0) for x, q in c['law']), c['D'])
def tail(c, u): return Fr(sum(q for x, q in c['law'] if x >= u), c['D'])

# The three inequalities of the paper (Lemma 5): for all n >= 1, b > 0 and all laws with mean zero.
INEQ = {
 '(i)   P(I_8n > -3b) <= 8p + 28e^2': lambda c: c['low'] is None or c['low'] <= 8 * c['p'] + 28 * c['e'] ** 2,
 '(ii)  n g(2b) >= (1 - 7(e+p)) b':   lambda c: c['n'] * g(c, 2 * c['b']) >= (1 - 7 * (c['e'] + c['p'])) * c['b'],
 '(iii) p >= n P(X >= 5b) (a - p)':   lambda c: c['p'] >= c['n'] * tail(c, 5 * c['b']) * (c['a'] - c['p'])}
SAYS = [lambda c: c['low'] is not None and 8 * c['p'] + 28 * c['e'] ** 2 < 1,
        lambda c: 7 * (c['e'] + c['p']) < 1, lambda c: tail(c, 5 * c['b']) > 0 and c['a'] > c['p']]
WRONG = {
 '(i) without the trials that rise':    lambda c: c['low'] is None or c['low'] <= 28 * c['e'] ** 2,
 '(i) with p in place of 8p':           lambda c: c['low'] is None or c['low'] <= c['p'] + 28 * c['e'] ** 2,
 '(i) without the failed trials':       lambda c: c['low'] is None or c['low'] <= 8 * c['p'],
 '(ii) without the factor n':           lambda c: g(c, 2 * c['b']) >= (1 - 7 * (c['e'] + c['p'])) * c['b'],
 '(ii) with 2 in place of 7':           lambda c: c['n'] * g(c, 2 * c['b']) >= (1 - 2 * (c['e'] + c['p'])) * c['b'],
 '(ii) with 2b on the right':           lambda c: c['n'] * g(c, 2 * c['b']) >= (1 - 7 * (c['e'] + c['p'])) * 2 * c['b'],
 '(iii) with a in place of a - p':      lambda c: c['p'] >= c['n'] * tail(c, 5 * c['b']) * c['a'],
 '(iii) with 3b in place of 5b':        lambda c: c['p'] >= c['n'] * tail(c, 3 * c['b']) * (c['a'] - c['p'])}

def plateau(law, n, low, length):
    """P(there is T in (n, 2n] with S_k >= low for T <= k <= T + length)."""
    D = sum(q for _, q in law); v = {(0, 0): 1}; done = Fr(0)   # state: position, number of k in a row since T
    for k in range(1, 2 * n + length + 1):
        w = {}
        for (s, r), m in v.items():
            for x, q in law:
                t = s + x
                # a run that starts at n+1 or later counts; its first point must be at most 2n
                u = (r + 1 if r or n < k <= 2 * n else 0) if t >= low else 0
                if u == length + 1: done += Fr(m * q, D ** k); continue
                w[t, u] = w.get((t, u), 0) + m * q
        v = w
    return done

def concentration(law, n, r):
    """Lemma 4 squared: P(|S_n| <= r)^2 sigma n / r^2, to be at most 49. Here sigma = E(X-X')^2 and r >= max |X-X'|."""
    D = sum(q for _, q in law); v = {0: 1}
    sigma = Fr(sum(q * s * (x - y) ** 2 for x, q in law for y, s in law), D * D)
    assert r >= max(x for x, _ in law) - min(x for x, _ in law)
    for _ in range(n):
        w = {}
        for s, m in v.items():
            for x, q in law: w[s + x] = w.get(s + x, 0) + m * q
        v = w
    return Fr(sum(m for s, m in v.items() if abs(s) <= r), D ** n) ** 2 * sigma * n / r ** 2

def feller_positive(ns):
    """P(S_n > 0) for the fair game of the README: win 2^k with probability 2^-k/(k(k+1)), pay 1. Floating point."""
    N = max(ns); K = 1
    while 2 ** K <= 2 * N: K += 1
    J = [(2 ** k - 1, 2.0 ** -k / (k * (k + 1))) for k in range(1, K + 1)]
    none, big = 0.6931471805599453, 0.0                      # P(no win) = log 2
    out, v = {}, {0: 1.0}
    for n in range(1, N + 1):
        w = {}
        for s, m in v.items():
            w[s - 1] = w.get(s - 1, 0.0) + m * none
            left = 1 - none
            for x, q in J:
                if s + x > N: break                          # from there the walk stays positive up to time N
                w[s + x] = w.get(s + x, 0.0) + m * q; left -= q
            big += m * left
        v = w
        if n in ns: out[n] = big + sum(m for s, m in v.items() if s > 0)
    return out

def main():
    ok = True
    def check(text, cond):
        nonlocal ok
        ok &= bool(cond); print(('  ok      ' if cond else '  WRONG   ') + text)
    L = laws()
    print('1. The three inequalities of Lemma 5, exact. In (i) only the cases with n <= 6 are tested.')
    C = [quantities(l, n, b) for l in L for n in (1, 2, 3, 5, 6, 8, 16) for b in (1, 2, 3, 4, 6, 9, 12)]
    for (name, f), says in zip(INEQ.items(), SAYS):
        tested = [c for c in C if c['low'] is not None or not name.startswith('(i) ')]
        check(f'{name}: {len(tested)} cases, {sum(map(says, tested))} of them say something', all(map(f, tested)))

    print('2. The plateau of Lemma 3, exact: P(S_k >= 2d for T <= k <= T+n, some T in (n, 2n]) >= P(I_n >= -d)^2 P(M_n >= 4d).')
    P = [(l, n, d, stay(l, sum(q for _, q in l), n, -d - 1, None) ** 2 * (1 - stay(l, sum(q for _, q in l), n, None, 4 * d)))
         for l in L[:26] for n in (1, 2, 3, 4) for d in (1, 2, 5)]
    check(f'{len(P)} cases, {sum(r > 0 for *_, r in P)} with a positive right side', all(plateau(l, n, 2 * d, n) >= r for l, n, d, r in P))

    print('3. Lemma 4, exact: P(|S_n| <= r)^2 sigma n / r^2 <= 49.')
    V = [concentration(l, n, r * (max(l)[0] - min(l)[0])) for l in L[:20] for n in (1, 4, 16, 40) for r in (1, 2)]
    check(f'{len(V)} cases, largest value {float(max(V)):.3f}', max(V) <= 49)

    print('4. Constants.')
    d, p = Fr(1, 100), Fr(1, 3200)
    check('Step 1: 28 delta^2 + 8p = 0.0053 < delta', 28 * d * d + 8 * p == Fr(53, 10000) < d)
    check('Step 2: 1 - 7(delta + p) > 1/2', 1 - 7 * (d + p) > Fr(1, 2))
    check('Step 3: delta - p > delta/2', d - p > d / 2)
    check('Step 4: 2 * 2 * 8^2 * (2/delta) = 51200', 2 * 2 * 64 * 2 / d == 51200)
    # sin(1/2)/(1/2) > 1 - (1/2)^2/6, and 1.09^2 * 10 pi < 49
    check('Lemma 4: (1 - 1/24)^-2 < 1.09 and 1.09^2 * 10 pi < 49', 1 / (1 - Fr(1, 24)) ** 2 < Fr(109, 100) and Fr(109, 100) ** 2 * 10 * Fr(355, 113) < 49)
    q = 1 / (4 * (3 + 64 * 64 / Fr(98, 100)))
    check('Symmetric laws: 0.99 - 2p > 0.98, q > 1/16800, 32 * 0.98 > 5^2', Fr(99, 100) - 2 * p > Fr(98, 100) and 16730 < 1 / q < 16800 and 32 * Fr(98, 100) > 25)

    print('5. Planted errors.')
    def caught(text, claim):
        check(('caught: ' if not claim else 'NOT CAUGHT: ') + text, not claim)
    for name, f in WRONG.items(): caught(name, all(map(f, C)))
    caught('plateau at 5d in place of 2d', all(plateau(l, n, 5 * d, n) >= r for l, n, d, r in P))
    caught('plateau without the condition I_n >= -d', all(plateau(l, n, 2 * d, n) >= 1 - stay(l, sum(q for _, q in l), n, None, 4 * d) for l, n, d, _ in P))
    caught('Lemma 4 with 1 in place of 49', max(V) <= 1)
    caught('Step 1 with p = delta/8', 28 * d * d + 8 * (d / 8) < d)

    print('6. Illustrations (floating point).')
    F = feller_positive([1, 4, 16, 64, 256, 1024])
    print('  the fair game of the README, P(ahead after n rounds):', ', '.join(f'n = {n}: {x:.3f}' for n, x in F.items()))
    A, B = walk.simulate(6, 12, 7)[0], walk.step_by_step(6, 12, 7)
    check('simulation in jumps = simulation step by step', all(abs(x - y) < 1e-9 for u, v in zip(A, B) for x, y in zip(u, v)))
    print('ALL TESTS PASS' if ok else 'SOME TEST FAILED')
    return ok

if __name__ == '__main__': sys.exit(0 if main() else 1)
