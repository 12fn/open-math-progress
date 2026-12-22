"""Exact test of the three-change bound behind the proposition on largest-belief
rules in unequal.md (proof in audit-opus/EXTENSION.md). Written by the page builder.

Channels 1 and 2 have relaxation time k=1, channel 3 has 1/R, an optional channel 4
has 1/R4, with R4 >= R >= 2 integers. A wait is given by q=exp(-t/k), a fraction, so
exp(-t/kappa)=q**R is exact. q=1 is no wait at all. For every start on the grid, every
wait, every state of the selected channel at each change and every reveal, we add up
    k_j*min(p_j,a) - k_i*min(x,a)
over three consecutive changes. All ties between largest beliefs are followed.
"""
from fractions import Fraction as F
from itertools import product

QS = (F(1), F(99, 100), F(1, 2), F(1, 50))


def largest_sum(a, rates, greedy):
    n = len(rates)
    k = [F(1, r) for r in rates]
    best, blocks = F(-10), 0

    def wait(p, q):
        return tuple(a + (v - a)*q**r for v, r in zip(p, rates))

    def go(cur, x, p, left, total):
        # x is the state of the selected channel at this change, p[cur] is unused
        nonlocal best, blocks
        if not left:
            blocks += 1
            best = max(best, total)
            return
        hidden = [j for j in range(n) if j != cur]
        top = max(p[j] for j in hidden)
        for j in hidden:
            if greedy and p[j] != top:
                continue
            gain = k[j]*min(p[j], a) - k[cur]*min(F(x), a)
            after = p[:cur] + (F(x),) + p[cur+1:]
            for seen in (0, 1):
                if (p[j] if seen else 1 - p[j]) == 0:
                    continue
                if left == 1:
                    go(j, seen, after, 0, total + gain)
                    break
                for q in QS:
                    # with no wait the state is the one just seen
                    for y in ((seen,) if q == 1 else (0, 1)):
                        go(j, y, wait(after, q), left - 1, total + gain)

    grid = (F(0), a/2, a, (1 + a)/2, F(1))
    for cur in range(n):
        for p in product(grid, repeat=n-1):
            full = p[:cur] + (F(0),) + p[cur:]
            for x in (0, 1):
                go(cur, x, full, 3, F(0))
    return best, blocks


def main():
    total = 0
    for a in (F(1, 7), F(1, 2), F(9, 10)):
        for rates in ((1, 1, 2), (1, 1, 10), (1, 1, 2, 3)):
            if len(rates) == 4 and a != F(1, 2):
                continue
            bound = a*(2 + F(1, rates[2]))          # 3*c_0, with k=1
            best, blocks = largest_sum(a, rates, True)
            total += blocks
            if best > bound:
                raise SystemExit(f'bound broken: a={a} rates={rates} {best}>{bound}')
            if len(rates) == 3:
                free, _ = largest_sum(a, rates, False)
                if free <= bound:
                    raise SystemExit('control failed: other rules should break the bound')
    print('three-change blocks of largest-belief rules, all within the bound:', total)
    print('control: other destinations break the bound in every three-channel case')

    # Two slow channels, gap t, q=exp(-t/k): net gain per entry at least a*k*(1-q)-c.
    for a, R in product((F(1, 7), F(1, 2), F(9, 10)), (2, 10, 1000)):
        low, high = a*(2 + F(1, R))/3, a
        assert low < high
        for i in range(100):
            c = low + (high - low)*F(i, 100)
            q = (high - c)/(2*a)
            assert 0 < q < 1 and a*(1 - q) - c > 0
    # The example a=k=1/2, kappa=1/20, c=1/5, using exp(2)>7.
    assert F(1, 2)*(1 + F(1, 20))/3 == F(7, 40) < F(1, 5) < F(1, 4)
    assert (1 - F(1, 7))/4 - F(1, 5) == F(1, 70)
    print('two slow channels gain at every tested fee, and the example lies in the range')


if __name__ == '__main__':
    main()
