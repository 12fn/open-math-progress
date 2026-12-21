"""Exact comparisons with full type histograms and with integer packings."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb, factorial, lcm, prod
from pathlib import Path
import sys

sys.path.insert(0, "base")
from verify import insert, residue, components, pairings
from distances import inventory, packing, marginal


def read_prices():
    prices = defaultdict(list)
    for line in Path("certificates/vertices.tsv").read_text().splitlines():
        q, *price = line.split()
        y = [Q(z) for z in price]
        den = lcm(*(z.denominator for z in y))
        prices[int(q)].append((den, [int(z*den) for z in y]))
    return prices


def verify_packing(n, prices, types):
    for q, vertices in prices.items():
        best = packing(n, q)
        for b, count in best.items():
            # Check both bounds on the minimum without floating point.
            delta = [(sum(u*v for u,v in zip(b, row)) - den*count, den)
                     for den, row in vertices]
            assert all(x >= 0 for x, den in delta)
            assert any(x <= den*(q-2) for x, den in delta)
        for p in types:
            b = residue(p, q)
            s = b[1] + best[b[2:]]
            x = n - q*((n-s+q-1)//q)
            assert 0 <= s-x < q


def shared_edges(n, h, N, nh, grouped, chi2, bound2):
    # Appendix (17)-(18), including the sign of the projection.
    if n < 4:
        return "-", "-"
    u = Q(n, 2*n-1)
    v = u + Q(n*(n-1), (2*n-1)*(2*n-3)) - u*u
    keep = Q(marginal(n-1)[h-2], nh) if h > 1 else Q(0)
    eig = ((2*n-1)*keep-1)/(2*n-2)
    beta = -eig*(n-u)/((2*n-2)*v)
    bias = cross = err = Q(0)
    for p, row in grouped.items():
        prob = Q(sum(row), N)
        centered = p.count(1)-u
        rest = Q(row[h-1], nh)/prob - 1 - beta*centered
        bias += prob*rest
        cross += prob*rest*centered
        err += prob*rest*rest
    assert bias == cross == 0
    assert chi2 == beta*beta*v + err
    assert err <= bound2*comb(n, 2)/comb(n, 4)
    return beta, err


def check(n, joint):
    if n <= 7:
        literal = Counter((components(g, 1), len(components(g, 0)))
                          for g in pairings(tuple(range(2*n))))
        assert literal == joint
    grouped = defaultdict(lambda: [0]*n)
    for (p,h), count in joint.items():
        grouped[p][h-1] += count
    # No aliasing modulo n+1. A second full type table via contraction.
    assert inventory(n, n+1) == {residue(p, n+1): tuple(row)
                                 for p, row in grouped.items()}
    totals = marginal(n)
    N = prod(range(1, 2*n, 2))
    assert sum(totals) == N
    for p, row in grouped.items():
        z = prod(j**a * factorial(a) for j, a in Counter(p).items())
        assert sum(row)*z == (1 << (n-len(p)))*factorial(n)
    records = []
    for h, nh in enumerate(totals, 1):
        diff = {p: row[h-1]*N-sum(row)*nh for p, row in grouped.items()}
        assert sum(diff.values()) == 0
        tv = Q(sum(map(abs, diff.values())), 2*N*nh)
        chi2 = sum(Q(d*d, N*nh*nh*sum(grouped[p])) for p,d in diff.items())
        bound2 = (Q(N, totals[0])-1)*(Q(N, nh)-1)/comb(n, 2)
        assert 4*tv**2 <= chi2 <= bound2
        beta, err = shared_edges(n, h, N, nh, grouped, chi2, bound2)
        records.append(f"{n}\t{h}\t{tv}\t{chi2}\t{bound2}\t{beta}\t{err}")
        if n == 18 and h == 1:
            for q in range(1, 7):
                collapsed = Counter()
                for p, d in diff.items():
                    collapsed[residue(p, q)] += d
                value = Q(sum(map(abs,collapsed.values())), 2*N*nh)
                assert value <= tv and value < Q(1,125)
                print("n=18  h=1  q=", q, " TV=", value, file=sys.stderr)
    return grouped, records


def main():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    prices = read_prices()
    assert sorted(prices) == list(range(2, 14))
    joint = Counter({((1,),1): 1})
    lines = ["n\th\tTV\tchi2\tepsilon_squared\tbeta\tremainder_squared"]
    for n in range(2, 21):
        joint = insert(joint, n-1)
        hist, records = check(n, joint)
        verify_packing(n, prices, hist)
        lines.extend(records)
    output = "\n".join(lines)+"\n"
    if sys.argv[1:] == ["--emit"]:
        sys.stdout.write(output)
    else:
        assert Path("certificates/types.tsv").read_text() == output
        print(f"All {len(lines)-1} type comparisons and packing checks passed.")


if __name__ == "__main__":
    main()
