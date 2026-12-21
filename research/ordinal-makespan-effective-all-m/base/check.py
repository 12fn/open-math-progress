"""Independent certificate checker. Python standard library, no generator."""
from fractions import Fraction
import json
from pathlib import Path


def need(ok, why):
    if not ok:
        raise ValueError(why)


def upper(m, word):
    # Check scaled affine inequalities, independently of the greedy rule.
    if m == 4:
        first, period = 11, 136
        limits = [(20,116), (28,100), (49,0), (40,72)]
    elif m == 5:
        first, period = 27, 1500
        limits = [(150,1950), (230,1040), (345,465), (438,0), (345,930)]
    else:
        raise ValueError("unsupported machine count")
    need(type(word) is str and len(word) == first + period - 1, "bad interval")
    if m == 4:
        need(word.startswith("12344321") and word[8:11].count("2") == 1
             and word[10] == "2", "bad first eleven")
    else:
        need(word.startswith("1234554321") and word[10:27].count("1") == 2
             and "1" not in word[10:18] and word[26] == "1", "early picks on machine 1")
    need(sum(a for a, b in limits) >= period, "period increment")
    counts = [0] * m
    for k, label in enumerate(word, 1):
        need(label in "12345"[:m], "machine out of range")
        counts[int(label)-1] += 1
        for i, (a, b) in enumerate(limits, 1):
            # The initial words above already enforce the exceptional caps.
            if ((m, i) == (4, 2) and k < 11) or ((m, i) == (5, 1) and k < 27):
                continue
            if i == m and k < m+1:
                continue
            need(period*counts[i-1] <= a*k+b, f"cap at rank {k} machine {i}")
    # From rank first we checked one representative of each residue.
    # A shift by period raises the i-th floor by the integer a_i.


def inequalities(m, rows):
    ratio = Fraction(49, 34) if m == 4 else Fraction(73, 50)
    tests = []
    for tag, (den, *blocks) in rows.items():
        need(type(den) is int and den > 0 and blocks, "invalid scaling")
        used = [0] * m
        k = 0
        terms = {}
        for j, (size, alloc) in enumerate(blocks):
            need(type(size) is int and size > 0, "invalid job size")
            need(len(alloc) == m and all(type(v) is int and v >= 0 for v in alloc)
                 and sum(alloc) > 0, "invalid offline allocation")
            used = [x + size*v for x, v in zip(used, alloc)]
            k += sum(alloc)
            delta = size - (blocks[j+1][0] if j+1 < len(blocks) else 0)
            need(delta >= 0 and k <= 60000, "order or horizon")
            if delta:
                terms[k] = delta
        need(max(used) <= den, f"offline overload in {tag}")
        # Strict improvement would imply the following integer bound.
        tests.append((terms, (den*ratio.numerator - 1)//ratio.denominator))
    return tests


def lower(m, rows, verbose=False):
    tests = inequalities(m, rows)
    need(any(t == {m: 1} and b == 1 for t, b in tests), "need distinct initial picks")
    ranks = sorted(set(range(1, m+1)).union(*(set(t) for t, b in tests)))
    # Machine index i (zero based) got rank i+1. Deductions use monotonicity,
    # nonnegative coefficients, and conservation at each prefix.
    low = {k: [int(i < k) for i in range(m)] for k in ranks}
    high = {k: [k] * m for k in ranks}
    while True:
        changed = False
        for k in ranks:
            for i in range(m):
                h = min(high[j][i] for j in ranks if j >= k)
                for t, b in tests:
                    if k in t:
                        other = sum(w*low[j][i] for j, w in t.items() if j != k)
                        h = min(h, (b-other)//t[k])
                if h < high[k][i]:
                    high[k][i] = h
                    changed = True
            if sum(high[k]) < k or any(a > b for a, b in zip(low[k], high[k])):
                if verbose:
                    print(f"m={m}, contradiction at k={k}, lower {low[k]} upper {high[k]}")
                return
            for i in range(m):
                rest = sum(high[k]) - high[k][i]
                new = max(k-rest, max(low[j][i] for j in ranks if j <= k))
                if low[k][i] < new:
                    low[k][i] = new
                    changed = True
        if not changed:
            raise ValueError("no contradiction established")


def check(m, cert, verbose=False):
    upper(m, cert["schedule"])
    lower(m, cert["instances"], verbose)


if __name__ == "__main__":
    for m in (4, 5):
        check(m, json.loads(Path(f"cert{m}.json").read_text()), True)
        print(f"m={m}, passed both directions")
