"""Second check of the examples. Standard library only, integers only.

Written from equation (7) of arXiv:2201.02787v2 by a different session from the
one that wrote audit-opus/, without reusing its code. Method:

* J_n is the optimal cost of n slots and nothing afterwards. It is found by
  backward induction over the states that can be reached from the starting state,
  so no age or lag is cut off.
* All costs are >= 0, and from age u the rest costs at most N(u) = u/(1-a) + a/(1-a)^2
  if one never sends again. So every infinite-horizon action cost lies between its
  n-slot value and that value plus tail = a^n N(T+n).
* Numbers are integers in units of 2^-80, always rounded down. Each slot has at
  most three roundings in a row, so n-slot values are too small by at most 3n units.
"""
import sys
from fractions import Fraction as Q
from math import lcm

ONE = 1 << 80


def over(xs):
    """Integers and a common denominator."""
    d = lcm(*(Q(x).denominator for x in xs))
    return [int(Q(x) * d) for x in xs], d


def enclose(p, P, a, B, Ep, Es, h12, h21, arrivals, start, n):
    """Intervals for the infinite-horizon costs at start = (E,T,tau,Cprev,H).

    H is 1 (harvesting) or 2 (dry). arrivals = {units: probability} while in H1.
    """
    E0, T0, k0, c0, H0 = start
    m = len(p)
    C = range(m)
    assert all(sum(r) == 1 and min(r) >= 0 for r in P) and all(0 <= x <= 1 for x in p)
    assert sum(arrivals.values()) == 1 and E0 >= Ep + Es and 0 < a < 1
    pn, pd = over(p)
    flat, D = over([x for r in P for x in r])
    M = [flat[m * i:m * i + m] for i in C]
    power = {1: M}                                    # power[k] / D^k = P^k
    for k in range(2, k0 + n + 1):
        A = power[k - 1]
        power[k] = [[sum(A[i][j] * M[j][l] for j in C) for l in C] for i in C]
    # (units, next H, weight including the discount) for each current H
    moves = {1: [(u, g, a * w * x) for u, w in arrivals.items() if w
                 for g, x in ((1, 1 - h12), (2, h12)) if x],
             2: [(0, g, a * x) for g, x in ((1, h21), (2, 1 - h21)) if x]}
    lists = {}
    for H in (1, 2):
        w, d = over([z[2] for z in moves[H]])
        lists[H] = [(u, g, x) for (u, g, _), x in zip(moves[H], w)], d

    # Reachable states: slot t has ages 1..t and T0+t, lags k <= t and k0+t.
    def ages(t):
        return sorted(set(range(1, t + 1)) | {T for T in range(max(T0 + t, 1), T0 + t + 1)})

    def lags(t):
        return list(range(1, t + 1)) + [k0 + t]

    nxt = None
    for t in reversed(range(n)):
        def cont(e, T, k, c, H):
            """Discounted expected cost from the next slot on, e = energy left."""
            if nxt is None:
                return 0
            mv, d = lists[H]
            return sum(x * nxt[min(e + u, B), T, k, c, g] for u, g, x in mv) // d

        cur = {}
        for T in ages(t):
            for H in (1, 2):
                for e in range(B + 1):
                    if e >= Ep + Es:
                        skip = [T * ONE + cont(e - Ep, T + 1, 1, i, H) for i in C]
                        send = [((pd - pn[i]) * (T * ONE + cont(e - Ep - Es, T + 1, 1, i, H))
                                 + pn[i] * cont(e - Ep - Es, 1, 1, i, H)) // pd for i in C]
                        best = [min(x, y) for x, y in zip(skip, send)]
                    for k in lags(t):
                        for c in C:
                            v = wait = T * ONE + cont(e, T + 1, k + 1, c, H)
                            if e >= Ep + Es:
                                row = power[k][c]
                                probe = sum(row[i] * best[i] for i in C) // D ** k
                                v = min(wait, probe)
                            cur[e, T, k, c, H] = v
                            if t == 0 and (e, T, k, c, H) == start:
                                out = dict(wait=wait, probe=probe, skip=skip, send=send)
        nxt = cur
    tail = a ** n * ((T0 + n) / (1 - a) + a / (1 - a) ** 2)
    f = lambda v: (Q(v, ONE), Q(v + 3 * n, ONE) + tail)
    law = [Q(x, D ** k0) for x in power[k0][c0]]
    return dict(wait=f(out['wait']), probe=f(out['probe']),
                skip=[f(v) for v in out['skip']], send=[f(v) for v in out['send']],
                law=law, tail=tail)


def choice(r, i):
    """The action proved strictly optimal after seeing channel i, if any."""
    if r['send'][i][1] < r['skip'][i][0]:
        return 'send'
    if r['skip'][i][1] < r['send'][i][0]:
        return 'skip'
    return 'not decided'


def show(title, r, p):
    print(title)
    print(f"   wait - probe at least {float(r['wait'][0] - r['probe'][1]):.5f}"
          f"   (error bound {float(r['tail']):.1e})")
    for i, x in enumerate(p):
        print(f"   p={str(x):6} seen with probability {float(r['law'][i]):.4f}:"
              f" skip {float(r['skip'][i][0]):.5f}  send {float(r['send'][i][0]):.5f}  {choice(r, i)}")


def reversal(r, p, low, high):
    return (p[low] < p[high] and r['law'][low] > 0 and r['law'][high] > 0
            and r['probe'][1] < r['wait'][0]
            and choice(r, low) == 'send' and choice(r, high) == 'skip')


def need(ok, what):
    if not ok:
        sys.exit('REJECT: ' + what)


def main():
    p3 = [Q(2, 5), Q(1, 2), Q(9, 10)]
    P3 = [[Q(x, 10) for x in r] for r in ((8, 2, 0), (1, 1, 8), (0, 1, 9))]
    x, y, g = range(3)
    paper = dict(B=9, Ep=1, Es=1, h12=Q(3, 10), h21=Q(3, 10), arrivals={0: Q(3, 5), 1: Q(2, 5)})

    r = enclose(p3, P3, Q(9, 10), start=(3, 6, 6, g, 2), n=N9, **paper)
    show('Three channel states, discount 9/10, state (3,6,6,g,H2)', r, p3)
    need(reversal(r, p3, x, y) and choice(r, g) == 'send', 'three states, 9/10')

    r = enclose(p3, P3, Q(4, 5), start=(3, 4, 4, y, 2), n=60, **paper)
    show('Three channel states, discount 4/5, state (3,4,4,y,H2)', r, p3)
    need(reversal(r, p3, x, y) and choice(r, g) == 'send', 'three states, 4/5')

    r = enclose(p3, P3, Q(1, 2), 3, 1, 1, Q(3, 10), Q(0), {1: Q(1)}, (3, 2, 1, x, 2), 50)
    show('Hand proof, discount 1/2, state (3,2,1,x,H2), no harvesting', r, p3)
    for lo, hi, gap in ((r['probe'], r['wait'], Q(313, 1250)), (r['send'][x], r['skip'][x], Q(17, 50)),
                        (r['skip'][y], r['send'][y], Q(43, 100))):
        need(hi[0] - lo[1] <= gap <= hi[1] - lo[0] and hi[1] - hi[0] < Q(1, 10**9), 'hand-proof gap')
    print('   the three gaps 313/1250, 17/50 and 43/100 agree to nine digits')
    r = enclose(p3, P3, Q(1, 2), 4, 1, 1, Q(3, 10), Q(1, 40), {1: Q(1)}, (3, 2, 1, x, 2), 40)
    need(reversal(r, p3, x, y), 'hand proof with h21 = 1/40')
    print('   still a reversal with h21 = 1/40, B = 4 and a unit in every harvesting slot')

    p2 = [Q(2, 5), Q(9, 10)]
    two = lambda s: [[1 - s, s], [s, 1 - s]]
    slow = dict(B=2, Ep=1, Es=1, h12=Q(1, 2), h21=Q(1, 20), arrivals={1: Q(1)})
    r = enclose(p2, two(Q(1, 100)), Q(9, 10), start=(2, 2, 2, 0, 1), n=N9 + 20, **slow)
    show('Two channel states, switching 1/100, discount 9/10, state (2,2,2,bad,H1)', r, p2)
    need(reversal(r, p2, 0, 1), 'two states')

    p5 = [Q(1, 2), Q(1, 4), Q(1, 3), Q(1, 100), Q(99, 100)]
    P5 = [[Q(v, 1000) for v in row] for row in
          ((2, 497, 497, 2, 2), (2, 2, 2, 992, 2), (2, 2, 2, 2, 992), (2, 2, 2, 992, 2), (2, 2, 2, 2, 992))]
    r = enclose(p5, P5, Q(1, 2), 3, 1, 1, Q(1, 100), Q(1, 100), {1: Q(1)}, (3, 2, 1, 0, 2), 30)
    show('Five channel states, discount 1/2, state (3,2,1,0,H2)', r, p5)
    need(reversal(r, p5, 1, 2), 'five states')
    W = [(min(s[0], q[0]), min(s[1], q[1])) for s, q in zip(r['skip'], r['send'])]
    need(W[2][1] < W[0][0], 'Conjecture 3')
    print(f'   Conjecture 3: best cost {float(W[0][0]):.5f} at p=1/2 but only {float(W[2][0]):.5f} at p=1/3')

    r = enclose([Q(1, 10), Q(1)], [[Q(0), Q(1)], [Q(1), Q(0)]], Q(3, 5), 3, 1, 1, Q(1, 2), Q(0), {1: Q(1)},
                (3, 1, 1, 0, 2), 60)
    for i, want in ((0, Q(13, 4)), (1, Q(71, 20))):
        lo, hi = (min(r['skip'][i][j], r['send'][i][j]) for j in (0, 1))
        need(lo <= want <= hi and hi - lo < Q(1, 10**9), 'Conjecture 3, two states')
    print('Alternating channel, discount 3/5: best cost 13/4 at p=1/10 but 71/20 at p=1, to nine digits')
    for stay, pb, h21, gap in ((Q(1, 10), Q(9, 10), Q(0), Q(1, 5)), (Q(0), Q(1), Q(159, 10000), Q(3, 10))):
        r = enclose([Q(1, 10), pb], [[stay, 1 - stay], [1 - stay, stay]], Q(3, 5), 3, 1, 1, Q(1, 2), h21, {1: Q(1)},
                    (3, 1, 1, 0, 2), 40)
        W = [[min(r['skip'][i][j], r['send'][i][j]) for j in (0, 1)] for i in (0, 1)]
        need(W[1][0] - W[0][1] > gap, 'Conjecture 3, two states, variant')
        print(f'   staying with probability {stay}, p_b = {pb}, h21 = {h21}: {float(W[0][0]):.4f} and {float(W[1][0]):.4f}')

    print('Controls, which must not give a reversal:')
    r = enclose(p2, two(Q(1, 10)), Q(9, 10), start=(2, 2, 2, 0, 1), n=N9, **slow)
    show('   two states with switching 1/10', r, p2)
    need(not reversal(r, p2, 0, 1), 'control 1')
    r = enclose(p3, [[Q(1, 3)] * 3] * 3, Q(4, 5), start=(3, 4, 4, y, 2), n=60, **paper)
    show('   independent channel', r, p3)
    need(not any(reversal(r, p3, i, j) for i in range(3) for j in range(3)), 'control 2')
    print('ACCEPT: every example confirmed, both controls behave as they should.')


N9 = 80
if __name__ == '__main__':
    main()
