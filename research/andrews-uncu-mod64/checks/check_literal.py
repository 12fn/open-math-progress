"""Enumerate all ordinary partitions. Filter only after construction."""
import sys
from pathlib import Path


def partitions(n, cap):
    if n == 0:
        yield ()
    for t in range(1, min(n, cap)+1):
        for tail in partitions(n-t, t):
            yield (t,)+tail


def verify(data):
    lines = iter(data.splitlines())
    totals = {}
    for n in (0, 12, 20, 22, 42):
        counts = [0]*(n//2+1)
        for part in partitions(n, n):
            evens = [s for s in part if s % 2 == 0]
            odds = [s for s in part if s % 2 == 1]
            if len(set(evens)) == len(evens) and all(e < o for e in evens for o in odds):
                counts[max(evens, default=0)//2] += 1
        totals[n] = sum(counts)
        expected = ' '.join(map(str, [n, totals[n]]+counts)).encode()
        if next(lines, None) != expected:
            raise ValueError(f'bad counts for {n}')
    if next(lines, None) is not None:
        raise ValueError('extra record')
    for p in (7, 11):
        if p <= 3 or p % 4 != 3 or any(p % d == 0 for d in range(2, p)):
            raise ValueError('bad prime')
        t, rem = divmod(p*p-1, 6)
        # k=n=0, r=1 in 6.2 and 6.1 (11 only)
        if rem or totals[2*p+t] % (16 if p == 11 else 64) == 0:
            raise ValueError('progression')
        # k=1, n=0 in 6.3 for 11
        if p == 11 and (totals[t]-(p*p+3*p+3)*totals[0]) % 64 == 0:
            raise ValueError('scaling')
    return totals


if __name__ == '__main__':
    path = Path(sys.argv[1]) if sys.argv[1:] else Path(__file__).with_name('literal.txt')
    print('PASS literal:', verify(path.read_bytes()))
