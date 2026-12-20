"""Standalone local proof checker. No search, ranking, or contraction.
Usage: ./run python3 local.py counts.txt truth.bin
"""
from itertools import permutations
import sys


def check(n, binary, cert):
    # Dictionary keys are byte strings with indices 0,...,n-1
    # for magnitudes 1,...,n. Each value has one bit per choice of signs.
    identity = bytes(range(n))
    width = max(1, (1 << n) // 8)
    table = {}
    for perm in permutations(identity):
        raw = binary.read(width)
        if len(raw) != width:
            raise SystemExit("REJECT: short table")
        table[bytes(perm)] = int.from_bytes(raw, "little")

    # 'negative[k]' is the entire set of sign masks containing bit k.
    # To relabel bits by s -> s XOR delta, swap adjacent blocks for
    # each set bit of delta. Cache the shift and the lower-half mask.
    signs = range(1 << n)
    negative = [sum(1 << s for s in signs if s & (1 << k)) for k in identity]
    weights = [sum(1 << s for s in signs if s.bit_count() == j) for j in range(n+1)]
    swaps = [[(1 << k, ~negative[k]) for k in identity if delta & (1 << k)]
             for delta in signs]
    bins = {}
    total = 0
    for p, label in table.items():
        expected = int(p == identity)
        # Select the positive letter a and negative letter -b (indices
        # stored zero based). If a-b=1 use left sides, if -1 use right.
        for a in identity:
            for b in (a-1, a+1):
                if not 0 <= b < n:
                    continue
                i, j = p.index(a), p.index(b)
                if i > j:
                    i, j = j, i
                if a < b:
                    i += 1
                    j += 1
                block = p[i:j]
                win = table[p[:i] + block[::-1] + p[j:]]
                delta = sum(1 << x for x in block)
                for shift, low in swaps[delta]:
                    win = ((win & low) << shift) | ((win >> shift) & low)
                expected |= win & negative[b] & ~negative[a]
        if label != expected:
            raise SystemExit(f"REJECT: local equation n={n}, row={list(p)}")
        key = (p[0]+1, p[1]+1 if n > 1 else 0)
        if key not in bins:
            bins[key] = [0]*(n+1)
        histogram = bins[key]
        for j, mask in enumerate(weights):
            histogram[j] += (label & mask).bit_count()
        total += label.bit_count()

    for (a, b), hist in sorted(bins.items()):
        if cert.readline().split() != list(map(str, ["P", n, a, b, *hist])):
            raise SystemExit(f"REJECT: histogram n={n}, prefix={a},{b}")
    if cert.readline().split() != ["T", str(n), str(total)]:
        raise SystemExit(f"REJECT: total n={n}")
    print(f"local equations checked n={n}, count={total}", flush=True)


if __name__ == "__main__":
    with open(sys.argv[1], "rt") as cert, open(sys.argv[2], "rb") as binary:
        for n in range(1, 11):
            check(n, binary, cert)
        if cert.read().strip() or binary.read(1):
            raise SystemExit("REJECT: trailing data")
    print("ACCEPT")
