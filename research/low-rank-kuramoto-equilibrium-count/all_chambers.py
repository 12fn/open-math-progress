"""Exhaustive integer chamber check for n = 2..10 and r = 1..5, with both orientations.

For every ordered split with oscillator 1 in S this regenerates the witnesses in
memory, checks their signs with a second formula for the matrix entries, compares
the number of chambers with the formula, and doubles for the reversed splits.
"""
from collections import Counter
from pathlib import Path

from count import contribution, count
from generate import witnesses

HERE = Path(__file__).resolve().parent


def total(n, r):
    histogram = Counter()
    records = set()
    lines = []
    for entry in witnesses(n, r):
        subset, *coords = entry
        S = [i+1 for i in range(n) if subset >> i & 1]
        T = [j+1 for j in range(n) if not subset >> j & 1]
        x, y = coords[:len(S)], coords[len(S):]
        # Evaluate the signs by the geometric sum identity.
        A = [[((i*j)**r-1)//(i*j-1) for j in T] for i in S]
        primal = x + [sum(t*v for t, v in zip(col, x)) for col in zip(*A)]
        dual = [-sum(t*v for t, v in zip(row, y)) for row in A] + y
        dual[0] *= -1
        if primal[0] <= 0 or any(a*b <= 0 for a, b in zip(primal, dual)):
            raise ValueError((n, r, entry))
        key = (subset, tuple(v > 0 for v in primal))
        if key in records:
            raise ValueError(("duplicate", n, r, key))
        records.add(key)
        histogram[subset] += 1
        if (n, r) in ((8, 2), (9, 3)):
            lines.append(" ".join(map(str, entry)) + "\n")
    if lines and "".join(lines) != (HERE / f"witnesses-{n}-{r}.txt").read_text():
        raise ValueError("certificate file differs from generator")
    for s in range(1, (1 << n)-1, 2):
        p = s.bit_count()
        if histogram[s] != contribution(p, n-p, r):
            raise ArithmeticError((n, r, s, histogram[s]))
    return 2*len(records)


if __name__ == "__main__":
    for n in range(2, 11):
        row = [total(n, r) for r in range(1, 6)]
        if row != [count(n, r) for r in range(1, 6)]:
            raise ArithmeticError((n, row))
        print(n, row, flush=True)
