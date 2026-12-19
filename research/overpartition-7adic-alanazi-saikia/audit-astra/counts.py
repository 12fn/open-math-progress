"""Independent exact overpartition counts and pentagonal-series comparison.
Run with Python 3 (no dependencies). Output paths are relative to this file.
"""
from collections import Counter
from pathlib import Path
import csv

HERE = Path(__file__).resolve().parent
LIMIT = 4 * 7**3 * 6


def count_all(limit):
    # old[t] counts overpartitions of t using smaller sizes. For t >= size,
    # sum old[t - r*size] over r >= 1 by accumulating along each residue.
    # Each positive multiplicity has exactly one or two markings.
    old = [1] + [0] * limit
    for size in range(1, limit + 1):
        if size % 7 == 0:
            continue
        markings = 1 if size % 4 == 0 else 2
        for residue in range(min(size, limit - size + 1)):
            positive = old[residue]
            for t in range(size + residue, limit + 1, size):
                no_copies = old[t]
                old[t] = no_copies + markings * positive
                positive += no_copies
    return old


def euler_factor(seq, d, divide):
    """Apply f_d or 1/f_d by Euler's pentagonal number theorem."""
    shifts = []
    j = 1
    while d * j * (3*j - 1) // 2 < len(seq):
        for side in (-1, 1):
            shifts.append((d * j * (3*j + side) // 2, (-1)**j))
        j += 1
    out = seq.copy()
    if divide:
        # f_d * out = seq with constant term of f_d equal to 1.
        for n in range(len(seq)):
            for delta, sign in shifts:
                if delta > n:
                    break
                out[n] -= sign * out[n-delta]
    else:
        for delta, sign in shifts:
            for n in range(delta, len(seq)):
                out[n] += sign * seq[n-delta]
    return out


def product(factors, degree):
    """The list of (d, exponent) pairs specifies ordinary Euler products."""
    data = [1] + [0] * degree
    for d, exponent in factors:
        for _ in range(abs(exponent)):
            data = euler_factor(data, d, exponent < 0)
    return data


def v7(n):
    if not n:
        return float("inf")
    v = 0
    while n % 7 == 0:
        n //= 7
        v += 1
    return v


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    values = count_all(LIMIT)
    assert all(v > 0 for v in values)
    # Formula (1.1) at ell=7, mu=4, expanded independently of the count.
    predicted = product([(2,1),(7,2),(4,1),(56,1),(1,-2),(14,-1),(8,-1),(28,-1)], LIMIT)
    for n in range(LIMIT + 1):
        assert values[n] == predicted[n], (n, values[n], predicted[n])
    print(f"Exact agreement for all {LIMIT+1} counts, N=0..{LIMIT}.")
    print(f"P(0..10) = {values[:11]}")
    print(f"P({LIMIT}) = {values[-1]}")
    for k in (1, 2, 3):
        step = 4 * 7**k
        target = 1 + k // 2
        inds = list(range(step - 1, LIMIT + 1, step))
        hist = Counter(v7(values[t]) for t in inds)
        assert min(hist) == target, (k, hist)
        sharp = next(t for t in inds if v7(values[t]) == target)
        modulus = 7**(target+1)
        print(f"k={k}  n=0..{len(inds)-1}  required v>={target}  v frequencies {dict(sorted(hist.items()))}")
        print(f"  first sharp n={(sharp+1)//step-1} N={sharp} P={values[sharp]} residue={values[sharp]%modulus} mod {modulus}")
        print(f"  residues n=0..5 mod {modulus} = {[values[t]%modulus for t in inds[:6]]}")
    assert values[1371] % 343 == 196
    with (HERE / "counts.csv").open("w", newline="") as stream:
        out = csv.writer(stream, lineterminator="\n")
        out.writerow(("N", "P", "v7"))
        out.writerows((idx, value, v7(value)) for idx, value in enumerate(values))


if __name__ == "__main__":
    main()
