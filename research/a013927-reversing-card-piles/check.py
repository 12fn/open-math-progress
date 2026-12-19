#!/usr/bin/env python3
"""Standalone replay, OEIS labelling. Only the Python standard library is used."""
from pathlib import Path
import sys

def verify(n, data):
    if n not in (24, 26):
        raise ValueError("expected size 24 or 26")
    header, *moves = [int(x) for x in data.split()]
    if header != n:
        raise ValueError("wrong number of piles")
    if 3 * len(moves) != n * (2*n-1):
        raise ValueError("length does not attain the bound")
    board = [[k, k] for k in range(1, n+1)]
    for step, j in enumerate(moves, 1):
        if j < 1 or j >= n:
            raise ValueError(f"step {step}, invalid boundary {j}")
        left, right = board[j-1], board[j]
        a, b = min(left), max(right)
        if a == b:
            raise ValueError(f"step {step}, identical labels")
        left.remove(a)
        right.remove(b)
        left.append(b)
        right.append(a)
    if board != [[k, k] for k in range(n, 0, -1)]:
        raise ValueError("wrong final board")
    return len(moves)

if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: python3 check.py N FILE")
    try:
        n = int(sys.argv[1])
        count = verify(n, Path(sys.argv[2]).read_text(encoding="ascii"))
    except (ValueError, OSError) as exc:
        sys.exit(f"REJECT {exc}")
    print(f"OK n={n}, {count} adjacent exchanges, reversed")
