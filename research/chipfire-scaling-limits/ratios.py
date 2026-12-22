"""Exact outward enclosures of finite ratios, conditional on the saved counts."""
from pathlib import Path


def interval(number, cube):
    # Enclose number / cube^(1/3) to one millionth, using integers only.
    target = (number * 10**6)**3
    lo, hi = 0, 2 * 10**6
    assert lo**3 * cube <= target < hi**3 * cube
    while hi-lo > 1:
        k = (lo+hi)//2
        if k**3 * cube <= target:
            lo = k
        else:
            hi = k
    def decimal(k):
        return f'{k//10**6}.{k%10**6:06d}'
    return f'[{decimal(lo)}, {decimal(hi)})'


if __name__ == '__main__':
    source = Path(__file__).resolve().parent / 'counts.txt'
    for line in source.read_text().splitlines():
        if line.startswith('#'):
            continue
        n,h,t = map(int, line.split())
        if n in (15, 24, 33, 39, 40):
            print(n, h, t, interval(h, 2**(2*n)), interval(t, 2**(5*n)))
