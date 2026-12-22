"""Exact checks for zero regular lead time. Standard library only, about one minute.

Policies are (s, S, t, T) = (s1, S1, s2, S2). F(S) is the least cost with S1 = S.
Every stop and every minimum below is proved: upper bounds are exact costs of explicit policies, and lower
bounds are least residuals in whole numbers (see model.py).
"""
from fractions import Fraction as Q
from model import params, best, exact_cost, relaxed_lower, sharp_lower, suggest, lower, threshold

LEVELS = (20, 50, 90)


def first_stop(p, n, L, case='joint', smin=0):
    """brackets for F(smin+1), ... and the first S with F(S+1) >= F(S), both proved; checks strict falls before it"""
    X = {}
    for S in range(smin + 1, n + 1):
        X[S] = best(p, S, S if case == 'le' else L, case, smin)
        if S - 1 in X:
            if X[S][0] >= X[S - 1][1]:
                return S - 1, X
            assert X[S][1] < X[S - 1][0], 'undecided'
    raise AssertionError('no stop found')


def safe_rule(p, L, n=60):
    """section 6 of proof.md. Returns (stop, exact global minimum, policy)."""
    B, low = None, {}
    for S in range(1, n):
        low[S], up, w = best(p, S, L)
        if B is None or up < B[0]:
            B = (up, w)
        for k in LEVELS:                          # any truncation level gives a valid bound
            if relaxed_lower(p, S + 1, S + 1 + k) < B[0]:
                continue
            # B[0] is attained. No other target does better, and at the same target no other s1 does.
            m = B[1][1]
            assert all(low[j] >= B[0] for j in low if j != m)
            for s in range(m):
                if lower(p, s, m, L, *suggest(p, s, m, L)[1:3]) < B[0]:
                    assert any(sharp_lower(p, s, m, M) >= B[0] for M in (L, L + 8, L + 28, L + 60))
            return (S,) + B
    raise AssertionError('no stop')


def show(w):
    return '(%d,%d), no emergency orders' % w[:2] if w[2] is None else '(%d,%d,%d,%d)' % w


print('1. Rows of Table 7: lambda=5, nu=1, h=1, b=100, K_o=10, c_o=c_e=5')
#        K_e  mu    stop, min policy            separate stops   safe rule stop
ROWS = [(30, '1', 8, (14, 28, None, None), 28, 29), (30, '.8', 8, (0, 26, 13, 27), 27, 26),
        (30, '.5', 9, (0, 23, 12, 25), 24, 23), (50, '1', 8, (14, 28, None, None), 28, 28),
        (50, '.8', 8, (14, 27, None, None), 27, 27), (50, '.5', 9, (12, 26, None, None), 26, 28),
        (50, '.25', 9, (0, 20, 10, 24), 22, 20)]
for Ke, mu, n, w, le, safe in ROWS:
    p = params(5, mu, 1, 1, 100, 10, Ke, 5, 5)
    stop, X = first_stop(p, 20, 40)
    sr, cmin, wmin = safe_rule(p, 40)
    lestop, Y = first_stop(p, 40, 40, 'le')
    assert (stop, wmin, lestop, sr) == (n, w, le, safe)
    # up to the stop and one level after it, the best policy has S2 > S1: the S2 > S1 search stops there too
    assert all(X[S][2][3] and X[S][2][3] > S for S in range(1, stop + 2))
    apart = min(X[stop][1], Y[lestop][1])
    assert (apart > cmin) == ((Ke, mu) in [(30, '.8'), (30, '.5'), (50, '.25')])
    print('  K_e=%d mu=%-3s stop %d at %.6f | minimum %.6f at %s | loss %.2f%% | S2<=S1 search stops at %d (%.6f); '
          'better of two searches: loss %.4f%% | safe rule stops at %d' % (
              Ke, mu, stop, X[stop][1], cmin, show(wmin), 100 * (X[stop][1] / cmin - 1), lestop, Y[lestop][1],
              100 * (apart / cmin - 1), sr))
    if (Ke, mu) == (30, '.5'):
        head = X, Y, cmin
X, Y, cmin = head
assert cmin == Q(52803594977887431644888106807867662119, 1071757237377901195159895811052396396)
assert X[9][2] == (0, 9, 13, 25) and Y[24][2] == (0, 24, 12, 24)
print('  headline row: F(9) = %.9f, F(10) = %.9f, minimum = %s' % (X[9][1], X[10][1], cmin))
p = params(5, '.5', 1, 1, 100, 10, 30, 5, 5)
a, b = first_stop(p, 20, 40, 't<=S')[0], first_stop(p, 20, 40, smin=1)[0]
print('  headline row, other readings: s2 <= S1 required: stop %d; s1 >= 1 required: stop %d' % (a, b))
assert (a, b) == (12, 10)

print('2. The second example: lambda=h=c_o=1, mu=nu=1/10, b=50, K_o=4, K_e=29, c_e=8')
p = params(1, '.1', '.1', 1, 50, 4, 29, 1, 8)
stop, X = first_stop(p, 20, 24)
sr, cmin, wmin = safe_rule(p, 24)
lestop, _ = first_stop(p, 20, 24, 'le')
assert (stop, sr, wmin, lestop) == (5, 13, (0, 13, 7, 13), 13)
assert cmin == Q(4845571228025775680215, 272754889768094237141)
print('  stop 5 at %.6f; minimum %s = %.6f at %s; loss %.3f%%' % (
    X[5][1], cmin, cmin, show(wmin), 100 * (X[5][1] / cmin - 1)))
print('  the S2 <= S1 search stops at 13, which is optimal: this example does not cover separate searches')
a, b = first_stop(p, 20, 24, 't<=S')[0], first_stop(p, 20, 24, smin=1)[0]
print('  s2 <= S1 required: stop %d; s1 >= 1 required: stop %d' % (a, b))
assert (a, b) == (6, 6)

print('3. The second example for all 820 pairs s1 < S1 <= 40: threshold rules are best, monotone cost in s1 fails')
got = []
for S in range(1, 41):
    G = []
    for s in range(S):
        for L in (max(24, S + 6), S + 24, S + 50, S + 90):
            tT = threshold(s, suggest(p, s, S, L)[3])
            c = None if tT == 'other' else exact_cost(p, s, S, *tT)
            if c is not None and sharp_lower(p, s, S, L) == c:     # no emergency rule at all does better
                break
        else:
            raise AssertionError('no exact match')
        G.append(c)
    got += [(s, S) for s in range(S - 1) if G[s + 1] < G[s]]
    assert all(G[s + 1] != G[s] for s in range(S - 1)) and all(G[0] < x for x in G[1:])
    if S == 13:
        assert (G[6], G[7]) == (Q(1870071267620455, 104314597831631), Q(13805955257258, 770790247051))
print('  for S1 <= 40 the cost falls from s1 = s to s+1 exactly at (s, S1) =', got, 'and s1 = 0 is always best')
assert got == [(6, 12), (6, 13), (6, 14), (6, 15)]

print('4. Only policies with S2 <= S1: lambda=1, mu=.08, nu=.06, h=1, b=70, K_o=5, K_e=200, c_o=c_e=1')
p = params(1, '.08', '.06', 1, 70, 5, 200, 1, 1)
stop, X = first_stop(p, 30, 30, 'le')
c = exact_cost(p, 0, 24, 10, 24)
print('  stop %d at %.6f, but (0,24,10,24) costs %.6f' % (stop, X[stop][1], c))
assert stop == 21 and c < X[stop][0]

print('5. A large loss: lambda=1, mu=4, nu=1, h=.05, b=200, K_o=5, K_e=120, c_o=c_e=.5')
p = params(1, 4, 1, '.05', 200, 5, 120, '.5', '.5')
stop, X = first_stop(p, 10, 90)
sr, cmin, wmin = safe_rule(p, 90)
print('  stop %d at %.6f; minimum %.6f at %s; loss %.1f%%; safe rule stops at %d' % (
    stop, X[stop][1], cmin, show(wmin), 100 * (X[stop][1] / cmin - 1), sr))
assert (stop, wmin) == (4, (7, 22, None, None))

print('6. The family of section 5: lambda=1, mu=4, nu=1, K_o=1, c_o=c_e=0, K_e=1/h, b=1/h^3')
for h, cheap, T, n in (('.1', (10, 15), 23, 3), ('.05', (13, 21), 40, 3), ('.02', (18, 29), 87, 4),
                       ('.01', (22, 37), 160, 4), ('.005', (25, 46), 305, 5)):
    p = params(1, 4, 1, h, 1 / Q(h)**3, 1, 1 / Q(h), 0, 0)
    L, U, V = T + 15, [], []
    for S in range(1, n + 2):
        up = best(p, S, L)[1]
        low = []
        for s in range(S):
            v = lower(p, s, S, L, *suggest(p, s, S, L)[1:3])
            low.append(v if v > up + Q(1, 10**6) else sharp_lower(p, s, S, L, 2**200))
        U.append(up)
        V.append(min(low))
    assert all(U[k + 1] < V[k] for k in range(n - 1)) and V[n] >= U[n - 1]
    c = exact_cost(p, *cheap, None, None)
    print('  h=%-5s stop %d at %.4f, but (%d,%d) without emergency orders costs %.4f: at least %.0f%% too much' % (
        h, n, U[n - 1], *cheap, c, 100 * (U[n - 1] / c - 1)))

print('PASS: all zero-lead-time checks')
