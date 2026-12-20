#!/usr/bin/env python3
"""Standalone verifier. Usage: python3 check.py certificate.txt"""
from itertools import combinations, product
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def histogram(n, rooks):
    """Count attacks on every vacancy by walking to the first rook or edge."""
    board = [[False] * n for _ in range(n)]
    for i, j in rooks:
        board[i][j] = True
    freq = [0] * 5
    for y in range(n):
        for x in range(n):
            if board[y][x]:
                continue
            count = 0
            for dy, dx in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                i, j = y + dy, x + dx
                while 0 <= i < n and 0 <= j < n:
                    if board[i][j]:
                        count += 1
                        break
                    i += dy
                    j += dx
            freq[count] += 1
    return freq


def inspect(data):
    """Check coverage, simple exclusions and the upper bound before any scan."""
    lines = data.splitlines()
    pos = 0
    pending = []
    for side in (7, 8):
        for top in range(1, 5):
            require(lines[pos] == f"{side} {top}", "wrong case header")
            pos += 1
            for r in range(1, side):
                line = lines[pos]
                pos += 1
                require(len(line) == side - 1, "wrong row width")
                for c, code in enumerate(line, 1):
                    # Arbitrary supports of these sizes. Only their sizes
                    # matter for counting the four kinds of intersections.
                    areas = [0, 0, 0]
                    for i, j in product(range(side), repeat=2):
                        areas[(i >= r) + (j >= c)] += 1
                    zero, cross, inside = areas
                    need = sum(zero for _ in range(top + 1))
                    spaces = side ** 2
                    possible_min = side - min(r, c)
                    if side == 8 and top == 2 and need <= 48:
                        valid = code == 'K'  # already >=16 rooks
                    elif need + possible_min > spaces:
                        valid = code == 'L'
                    elif need + inside < spaces:
                        valid = code == 'U'
                    elif cross < zero or cross > sum(zero for i in (1, 2) if i <= top):
                        valid = code == 'M'
                    else:
                        valid = code == 'X'
                        pending.append((side, top, side-r, side-c, spaces-need, zero))
                    require(valid, f"invalid reason {code!r} at {(side,top,r,c)}")
    require(lines[pos:] and lines[pos] == "board", "missing placement")
    grid = lines[pos+1:]
    require(len(grid) == 8 and all(len(s) == 8 and set(s) <= {'.','R'} for s in grid),
            "malformed board")
    rooks = [(i,j) for i,row in enumerate(grid) for j,a in enumerate(row) if a == 'R']
    require(len(rooks) == 16 and histogram(8, rooks) == [16,16,16,0,0],
            "invalid 8 by 8 witness")
    return pending


def scan(n, b, u, v, k, t):
    """No symmetry reduction. First enumerate subsets of the abstract
    rectangle using all its lines, then try every embedding in board order.
    No attack calculation is performed on a compressed board.
    """
    target = [t] * (b+1) + [0] * (4-b)
    checked = 0
    for shape in combinations(product(range(u), range(v)), k):
        if len({i for i,j in shape}) != u or len({j for i,j in shape}) != v:
            continue
        for rows in combinations(range(n), u):
            for cols in combinations(range(n), v):
                rooks = [(rows[i], cols[j]) for i,j in shape]
                require(histogram(n, rooks) != target, f"solution found: {rooks}")
                checked += 1
    require(checked > 0, "empty exceptional scan")
    print(f"n={n}, b={b}, u={u}, v={v}, k={k}: {checked} boards, no solution")


def verify(data):
    for case in inspect(data):
        scan(*case)
    print("PASS: all seven impossible. 8x8 [0,2] minimum 16, histogram 16 16 16 0 0.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 check.py certificate.txt")
    try:
        verify(Path(sys.argv[1]).read_text(encoding="ascii"))
    except (ValueError, IndexError) as exc:
        sys.exit(f"REJECT: {exc}")
