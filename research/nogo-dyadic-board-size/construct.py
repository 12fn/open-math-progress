"""Construct a balanced NoGo position of value 2**(-e)."""
from math import isqrt

A = ("XXX", "XXX", "O.O", "OXO", "OOO")
B = ("XOX", "X.X", "O.O", "OXO", "OOX")
HALF_END = (*B[:4], "OOO")
D = ("XXXXX", "XOOOX", "O...O", "OXOXO", "OOXOO")
END = ("XXXXX", "XOOXX", "O..XX", "OXOXX", "OOXXX")
ONE = ["..XX", "XOXX", "XOXO", "OOOO"]
SWAP = str.maketrans("XO", "OX")


def layout(n):
    """n = e - 1. Return side, capacity per row, and occupied rows of blocks."""
    t = isqrt(53*n)
    s = t + (t*t < 53*n) + 20
    s += (s - (5*n+5)) % 2
    k = (s-7)//8
    return s, k, (n+k-1)//k


def build(e):
    if e < 0:
        raise ValueError("nonnegative exponent required")
    if e == 0:
        return ONE.copy()
    n = e-1
    s, k, r = layout(n)

    def stamp(rows, x, y, tile, reverse=False):
        for j, line in enumerate(tile):
            rows[y+j][x:x+len(line)] = line[::-1] if reverse else line

    top = [list("X"*s) for _ in range(7)]
    stamp(top, 1, 1, A)
    stamp(top, 4, 1, HALF_END)
    stamp(top, 0, 0, [".O"])

    bottom = [list("X"*s) for _ in range(6*r+1)]
    if n:
        stamp(bottom, 2, 1, A)
    for i in range(n):
        row, j = divmod(i, k)
        back = row % 2 == 1
        x = 5 + 8*(k-1-j if back else j)
        y = 1 + 6*row
        d = END if i == n-1 else D
        stamp(bottom, x, y, [p+q for p,q in zip(B,d)], back)
        # The first pair of a run connects up to the last pair above.
        if j == 0 and row:
            stamp(bottom, 5+8*k if back else 4, y-4, ["O"]*7)
    stamp(bottom, 0, 6*r, [".O"])
    top = ["".join(row) for row in top]
    bottom = ["".join(row).translate(SWAP) for row in bottom]
    remaining = (s*s-5*n-5)//2 - sum(row.count("X") for row in top+bottom)
    cells = (s-8-6*r)*s
    assert 0 <= remaining <= cells
    strip = "X"*remaining + "O"*(cells-remaining)
    return top + [strip[i:i+s] for i in range(0,cells,s)] + bottom


if __name__ == "__main__":
    import sys
    print(*build(int(sys.argv[1])), sep="\n")
