"""Check extension.txt against a replayed opening table. Literal DP through 27."""
from functools import cache
from pathlib import Path
import sys


def mex(values):
    possible = set(values)
    return next(i for i in range(len(possible)+1) if i not in possible)


@cache
def literal(numbers):
    return mex(literal(tuple(y for y in numbers if y % x)) for x in numbers)


def verify(openings, extension):
    lines = Path(openings).read_text().splitlines()
    if len(lines) != 76:
        raise ValueError("row count")
    tail = []
    for n, line in enumerate(lines, 1):
        i, g, *options = map(int, line.split())
        if (i, g, len(options)) != (n, mex(options), n-1):
            raise ValueError(f"row {n}")
        if n <= 27:
            board = tuple(range(2, n+1))
            if literal(board) != g or options != [
                literal(tuple(y for y in board if y % x)) for x in board
            ]:
                raise ValueError(f"literal DP {n}")
        if n >= 66:
            wins = [x for x, v in enumerate(options, 2) if v == 0]
            tail.append(" ".join(map(str, [n, g, *wins])))
    if Path(extension).read_bytes() != ("\n".join(tail)+"\n").encode():
        raise ValueError("extension mismatch")


if __name__ == "__main__":
    verify(*sys.argv[1:])
    print("OK literal play through 27, mex through 76 and extension summary")
