"""Small independent check by tracing actual breakpoint graphs of rooted circles."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path

import sys

base = Path(sys.argv[1] if len(sys.argv) > 1 else "certificates")


def cycles(circle):
    # Entry and exit of +i are 2*(i-1), 2*(i-1)+1. Reverse them for -i.
    size = len(circle)*2
    start = [2*(abs(i)-1)+(i < 0) for i in circle]
    grey = [None]*size
    for left, right in zip(start[-1:]+start[:-1], start):
        grey[left ^ 1] = right
        grey[right] = left ^ 1
    used = [False]*size
    result = []
    for i in range(size):
        if not used[i]:
            length = 0
            v = i
            while not used[v]:
                used[v] = used[grey[v]] = True
                x = grey[v]
                # Follow the identity genome edge.
                v = (x+1 if x%2 else x-1) % size
                length += 1
            result.append(length)
    return tuple(sorted(result))


def run():
    expected = {}
    with (base/"cycles.tsv").open() as f:
        next(f)
        for line in f:
            n, seq, u, s = line.split()
            if int(n) <= 9:
                expected.setdefault(int(n), {})[tuple(map(int, seq.split(",")))] = (int(u), int(s))
    for n in range(1, 10):
        counts = [Counter(), Counter()]
        for order in permutations(range(2,n+1)):
            counts[0][cycles((1,)+order)] += 1
            if n <= 8:
                for signs in product([-1,1], repeat=n-1):
                    counts[1][cycles((1,)+tuple(a*b for a,b in zip(order, signs)))] += 1
        for i, observed in enumerate(counts):
            if i == 1 and n > 8:
                continue
            target = Counter({p:v[i] for p,v in expected[n].items()})
            if observed != target:
                sys.exit(f"REJECT direct cycle count n={n} signed={i}")
        print(f"PASS n={n} unsigned {counts[0].total()}",
              f"signed {counts[1].total()}" if n <= 8 else "")


if __name__ == "__main__":
    run()
