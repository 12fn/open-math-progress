"""Exact tests for the page on olives on a linear pizza. Standard library only.

A row is a tuple of 0 and 1 (1 = olive). Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import sys
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, pi, sqrt


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def lead(row):
    """Olives of the player to move minus olives of the other one, both playing their best (all intervals)."""
    n, v = len(row), list(row)
    for length in range(2, n + 1):
        v = [max(row[i] - v[i + 1], row[i + length - 1] - v[i]) for i in range(n - length + 1)]
    return v[0]


def lead_against_pairs(row, i=0, j=None):
    """Alice's best lead if Bob always takes the neighbour (the other slice of the pair)."""
    j = len(row) if j is None else j
    if i == j:
        return 0
    return max(row[i] - row[i + 1] + lead_against_pairs(row, i + 2, j),
               row[j - 1] - row[j - 2] + lead_against_pairs(row, i, j - 2))


def walk(row):                                    # S_0, ..., S_N
    s = [0]
    for i in range(0, len(row), 2):
        s.append(s[-1] + row[i + 1] - row[i])
    return s


def m(k):                                         # mean distance of a fair walk after k steps
    return F(k * comb(k - 1, (k - 1) // 2), 2 ** (k - 1)) if k else F(0)


def row_of(word, odd_length):
    """Olives with the given parities, no two adjacent, both ends empty."""
    pos, last = [], 0
    for parity in word:
        p = last + 2
        p += p % 2 != parity
        pos.append(p)
        last = p
    n = last + 1
    n += n % 2 != odd_length
    return tuple(int(i in pos) for i in range(1, n + 1))


def main():
    # the example of the page
    row = (0, 1, 1, 0, 0, 1, 0, 1)
    need(walk(row) == [0, 1, 0, 1, 2] and lead(row) == 2 and lead_against_pairs(row) == 2, "example")
    print("example, olives on 2, 3, 6, 8 of 8 slices: Alice gets 3, Bob gets 1")
    need(lead((0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0)) == 2, "example with 12 slices")

    for k in range(1, 13):
        need(m(k) == F(sum(abs(sum(w)) for w in product((1, -1), repeat=k)), 2 ** k), "formula for m(k)")
        need(m(k) ** 2 <= k and m(k) <= m(k + 1), "m(k) <= sqrt(k), increasing")

    print(" k   k/2+m/2      C_k   k/2+m      D_k  bound")
    for k in range(1, 13):
        total, wins = 0, 0
        for word in product((0, 1), repeat=k):
            total += k + lead(row_of(word, 0))
            wins += lead(row_of(word, 1)) >= 0
        c, d = F(total, 2 ** (k + 1)), F(wins, 2 ** k)
        low, high = F(k, 2) + m(k) / 2, F(k, 2) + m(k)
        need(low <= c <= high and (low == c) == (k <= 3), f"C_k, k = {k}")
        if k % 2:
            need(d == 0, f"D_k, k = {k}")
            bound = "-"
        else:
            bound = F(comb(k, k // 2), 2 ** k)
            need(d <= bound < 1 / sqrt(pi * k / 2), f"D_k, k = {k}")
            bound = f"{float(bound):.4f}"
        if k <= 6:                                # Table 1 of the source
            need((c, d) == ((F(1), F(3, 2), F(9, 4), F(23, 8), F(7, 2), F(131, 32))[k - 1],
                            (0, F(1, 2), 0, F(1, 4), 0, F(3, 16))[k - 1]), "Table 1")
        print(f"{k:2} {float(low):9.4f} {float(c):8.4f} {float(high):7.4f} {float(d):8.4f}  {bound}")
    print("k <= 6 agrees with Table 1 of the source")

    # every row of even length: both strategies, and the bounds for the average
    for n in (2, 4, 6, 8, 10, 12):
        leads, ends = {}, {}
        for row in product((0, 1), repeat=n):
            s, v = walk(row), lead(row)
            pairs = max(s[-1] - 2 * x for x in s)
            need(abs(s[-1]) <= v <= pairs == lead_against_pairs(row), f"strategies, {row}")
            leads.setdefault(sum(row), []).append(v)
            ends.setdefault(sum(row), []).append(abs(s[-1]))
        for k in range(1, n + 1):
            e, x = F(sum(leads[k]), len(leads[k])), F(sum(ends[k]), len(ends[k]))
            need(x <= e <= 2 * x and x <= m(k), f"averages, n = {n}, k = {k}")
    print("all rows with 2, 4, ..., 12 slices: the two strategies and the bounds for the averages hold")

    # odd length: Alice reaches half
    for n in (5, 7, 9, 11, 13):
        for p in range(1, n // 2 + 1):
            rows = [tuple(int(i in s) for i in range(n)) for s in combinations(range(n), 2 * p)]
            wins = sum(lead(r) >= 0 for r in rows)
            half = comb(n // 2, p) * comb(n // 2 + 1, p)
            need(F(wins, len(rows)) <= F(4 * p, n) + F(half, len(rows)), f"odd length, n = {n}, k = {2 * p}")
    print("all rows with 5, 7, ..., 13 slices and an even number of olives: the bound for the chance holds")
    print("ALL TESTS PASS")


if __name__ == "__main__":
    main()
