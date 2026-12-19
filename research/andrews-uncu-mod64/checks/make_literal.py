"""Group by largest even part, using 0 when no such part occurs."""
from pathlib import Path


def by_max(n):
    for m in range(0, n+1, 2):
        b = [0]*(n+1)
        b[m] = 1
        for s in range(2, m, 2):
            for t in range(n, s-1, -1):
                b[t] += b[t-s]
        for s in range(m+1, n+1, 2):
            for t in range(s, n+1):
                b[t] += b[t-s]
        yield b[n]


if __name__ == '__main__':
    with Path(__file__).with_name('literal.txt').open('w', encoding='ascii') as out:
        for n in (0, 12, 20, 22, 42):
            row = list(by_max(n))
            print(n, sum(row), *row, file=out)
