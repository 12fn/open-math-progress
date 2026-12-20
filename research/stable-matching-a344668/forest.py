"""Generate cert/counts.txt by counting pointer functions on directed masks."""
from itertools import product
from math import factorial, gcd, lcm, prod


def forest_count(rows):
    # Include the sentinel -1 as the only choice at an empty row.
    total = 0
    for f in product(*rows):
        done = 0
        for start in range(len(f)):
            path, v = 0, start
            while v >= 0 and not (done >> v & 1):
                if path >> v & 1:
                    break
                path |= 1 << v
                v = f[v]
            else:
                done |= path
                continue
            break
        else:
            total += 1
    return total


def census(n):
    edges = [(i, j) for i in range(n) for j in range(n) if i != j]
    size = 1 << len(edges)
    # For each row, table of possible targets, as well as the
    # contributions to column degrees and transposed mask.
    width = 1 << (n - 1)
    tables = []
    for i in range(n):
        row = []
        for mask in range(width):
            js = [j for b, (h, j) in enumerate(edges)
                  if h == i and (mask >> (b % (n - 1)) & 1)]
            row.append((js or [-1], sum(1 << (3*j) for j in js),
                        sum(1 << edges.index((j, i)) for j in js)))
        tables.append(row)
    # Low-order chunk corresponds to row zero.
    D = lcm(*range(1, n))
    C = [factorial(d)*factorial(n-1-d) for d in range(n)]
    weights = [0] * size
    transposed = [0] * size
    for x, chunks in enumerate(product(*tables[::-1])):
        rows, increments, flips = zip(*chunks[::-1])
        transposed[x] = sum(flips)
        if ([-1] not in rows):
            continue  # a total function on a nonempty finite set has a cycle
        good = forest_count(rows)
        if good:
            packed = sum(increments)  # three bits per degree, at most 4
            column = prod(C[packed >> (3*j) & 7] for j in range(n))
            weights[x] = good * column * prod(D // len(row) for row in rows)
    zeta = weights.copy()
    for b in range(len(edges)):
        bit = 1 << b
        for start in range(bit, size, 2*bit):
            for i in range(start, start+bit):
                zeta[i] += zeta[i-bit]
    scaled = sum(w * zeta[size-1-transposed[x]] for x,w in enumerate(weights))
    per_matching, rem = divmod(scaled, D**(2*n))
    if rem:
        raise ArithmeticError("nonintegral answer")
    total = factorial(n) * per_matching
    universe = factorial(n)**(2*n)
    g = gcd(total, universe)
    return n, per_matching, total, universe, total//g, universe//g


if __name__ == "__main__":
    for order in range(1, 6):
        print(*census(order), flush=True)
