"""Verify the fixed initial counts by one-level hitting probabilities."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import sys

DEFAULT = Path(__file__).parent / "extension.json"
VALUES = [1, 2, 5, 20, 100, 10000]


def solve(n, a, b, c, d):
    # q[i] = chance from i to reach i+1 before zero.
    # A down step requires returning from i-1 to i and trying again.
    # Thus f_i (1-q[i]) = g_i (1-q[i-1]) q[i].
    q = [Fraction(0)]
    for i in range(1, n):
        f = (i-1)*a + (n-i)*b
        g = i*c + (n-i-1)*d
        q.append(Fraction(f, f + g*(1-q[-1])))
    h = [None]*n + [Fraction(1)]
    for i in range(n-1, 0, -1):
        h[i] = q[i]*h[i+1]
    return h


def check(path):
    cert = json.loads(Path(path).read_text())
    pairs = list(combinations_with_replacement(VALUES, 2))
    if cert != dict(values=VALUES, sizes=[2, 40], orders="a<=c,b<=d",
                    comparisons=len(pairs)**2*sum(range(1, 40)), failures=0):
        raise ValueError("wrong extension totals")
    # Published values from the README and fixed-counts.md, computed there by hand.
    known = [(3, (3, 1, 4, 2), Fraction(1, 10)), (4, (3, 1, 4, 2), Fraction(7, 127)),
             (5, (2, 4, 3, 1), Fraction(56, 111))]
    if any(solve(n, *game)[1] != value for n, game, value in known):
        raise ValueError("recursion disagrees with the worked examples")
    count = 0
    for (a, c), (b, d) in product(pairs, repeat=2):
        old = solve(2, a, b, c, d)
        for n in range(2, 41):
            new = solve(n+1, a, b, c, d)
            for k in range(1, n):
                if not new[k] < old[k]:
                    raise ValueError((n, k, a, b, c, d))
                count += 1
            old = new
    if count != cert["comparisons"]:
        raise ValueError("incomplete")
    print(count, "strict comparisons for fixed initial counts")


if __name__ == "__main__":
    check(sys.argv[1] if len(sys.argv) > 1 else DEFAULT)
