"""Standalone check of a family of k balanced binary frequency squares of order n."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys


def check(data, n, k):
    if n <= 0 or n % 2 or k < 1:
        raise ValueError("invalid parameters")
    lines = data.split(b'\n')
    if len(lines) != k + 1 or lines[-1]:
        raise ValueError("expected exactly k LF-terminated lines")
    squares = lines[:-1]
    for i, s in enumerate(squares):
        if len(s) != n*n or set(s) != {48, 49}:
            raise ValueError(f"bad alphabet or length for square {i}")
        for j in range(n):
            if s[j*n:(j+1)*n].count(b'1') != n//2:
                raise ValueError(f"square {i}, row {j} unbalanced")
            if s[j::n].count(b'1') != n//2:
                raise ValueError(f"square {i}, column {j} unbalanced")
    expected = {(x, y): n*n//4 for x in b'01' for y in b'01'}
    for i, j in combinations(range(k), 2):
        if Counter(zip(squares[i], squares[j])) != expected:
            raise ValueError(f"bad ordered pairs for squares {i}, {j}")


if __name__ == '__main__':
    _, path, n, k = sys.argv
    check(Path(path).read_bytes(), int(n), int(k))
    print(f"PASS {path}  order {n}, size {k}")
