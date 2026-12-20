"""Direct checks of the two explicit domains. No triple-rule files needed."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def check(path, size, histogram):
    orders = path.read_text().splitlines()
    if len(orders)!=size or len(set(orders))!=size:
        raise ValueError(f'{path} wrong number of distinct rankings')
    names = '0123456789'
    if any(sorted(w)!=list(names) for w in orders):
        raise ValueError(f'{path} invalid ranking')

    def projections(S):
        return {''.join(sorted(S, key=w.index)) for w in orders}

    for a,b,c in combinations(names,3):
        p = projections((a,b,c))
        if {a+b+c, b+c+a, c+a+b} <= p or {a+c+b, c+b+a, b+a+c} <= p:
            raise ValueError(f'{path} cyclic triple {a}{b}{c}')
        if len(p)!=4:
            raise ValueError(f'{path} expected four orders on {a}{b}{c}')

    counts = Counter(len(projections(S)) for S in combinations(names,6))
    if counts!=histogram:
        raise ValueError(f'{path} unexpected histogram {counts}')
    print(f'{path}  {size} rankings, 120 triples passed, {sum(counts.values())} six-sets, '
          f'minimum {min(counts)}, counts {sorted(counts.items())}')
    return set(orders)


def main(folder):
    full = check(folder/'orders.txt', 1100, {39:32, 40:18, 41:24, 42:99, 43:24, 44:12, 45:1})
    core = check(folder/'core.txt', 140, {39:91, 40:57, 41:40, 42:13, 43:9})
    if not core < full:
        raise ValueError('not a subdomain')
    print('PASS lower bounds')


if __name__=='__main__':
    main(Path(sys.argv[1]))
