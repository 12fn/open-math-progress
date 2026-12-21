"""Check all residues by direct DFT and exact grouping, without formula.py."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from fractions import Fraction
from functools import cache, cmp_to_key, lru_cache
from math import comb, gcd, isqrt
import sys


def require(condition, *detail):
    if not condition:
        raise ValueError(detail)


def check_block(args):
    k, rows = args
    D = 1
    while D <= k:
        D *= 2
    h = D // 2
    zero = (0,)*D

    # Integers in the basis 1,xi,...,xi^(D-1), xi = exp(pi i/D).
    def terms(pairs):
        a = [0]*D
        for i, x in pairs:
            q, j = divmod(i, D)
            a[j] += -x if q % 2 else x
        return tuple(a)

    def add(a, b):
        return tuple(x+y for x, y in zip(a, b))

    def scale(a, n):
        return tuple(n*x for x in a)

    def conj(a):
        return (a[0],)+tuple(-x for x in a[:0:-1])

    @lru_cache(8192)
    def mul(a, b):
        if a == zero or b == zero:
            return zero
        a1 = [(i, x) for i, x in enumerate(a) if x]
        p = [0]*(2*D)
        for j, y in enumerate(b):
            if y:
                for i, x in a1:
                    p[i+j] += x*y
        return tuple(p[i]-p[i+D] for i in range(D))

    # Certified enclosures for 2 cos(pi j/D), endpoints scaled by S.
    @cache
    def bounds(j, S):
        if j == 0:
            return 2*S, 2*S
        if j == h:
            return 0, 0
        if h < j < D:
            a, b = bounds(D-j, S)
            return -b, -a
        require(0 < j < h)
        a, b = bounds(2*j, S)
        return isqrt(S*(2*S+a)), isqrt(S*(2*S+b))+1

    @cache
    def sign(a):
        require(conj(a) == a, "nonreal")
        if a == zero:
            return 0
        S = 1 << 32
        while True:
            lo = hi = a[0]*S
            for j in range(1, h):
                if a[j]:
                    x, y = bounds(j, S)
                    lo += min(a[j]*x, a[j]*y)
                    hi += max(a[j]*x, a[j]*y)
            if lo > 0 or hi < 0:
                return 1 if lo > 0 else -1
            S *= S

    def compare(a, b):
        return sign(tuple(x-y for x, y in zip(a, b)))

    @cache
    def read_poly(value, factor):
        # Lift a polynomial in 2 cos(pi/D) by the binomial theorem.
        coeffs = list(map(Fraction, value.split()))
        require(1 <= len(coeffs) <= h)
        p = terms((j-2*i, c*factor*comb(j, i)) for j, c in enumerate(coeffs)
                  if c for i in range(j+1))
        require(all(x == int(x) for x in p), "bad denominator")
        return tuple(map(int, p))

    # Use the original signs, no binary digit rule or support simplification.
    s = [(-1)**(comb(t, k) % 2) for t in range(D)]
    c = [terms((-2*j*t, x) for t, x in enumerate(s)) for j in range(D)]  # D*c_j
    c2 = [mul(v, conj(v)) for v in c]
    require(sum(a[0] for a in c2) == D*D)
    top = max(c2, key=cmp_to_key(compare))
    J = [i for i, a in enumerate(c2) if a == top]

    # Calculate beta/alpha and check the defining multiplication.
    ratios = {}
    for d in range(1-h, h):
        x = terms([(2*d, 1)])
        one = terms([(0, 1)])
        ratios[d] = terms((2*d*i, (-1)**i) for i in range(1, D//(2*gcd(d, D))))
        require(mul(ratios[d], add(one, x)) == add(one, scale(x, -1)))

    cos2 = [terms([(d, 1), (-d, 1)]) for d in range(h)]
    bases = [[mul(a, b) for b in cos2] for a in cos2]   # 4 * t_d * t_e
    order = sorted(set(sum(bases, [])), key=cmp_to_key(compare), reverse=True)
    require(order[0] == scale(one, 4) and sign(order[-1]) == 1)

    def squared(v):
        # Group the entire square, including conjugate cross terms.
        result = {}
        vals = [(i, x) for i, x in enumerate(v) if x != zero]
        for m, (i, x) in enumerate(vals):
            for j, y in vals[:m+1]:
                base = bases[i][j]
                val = mul(x, conj(y))
                if i != j:
                    val = add(val, conj(val))
                result[base] = add(result.get(base, zero), val)
        return {b: a for b, a in result.items() if a != zero}

    counts = Counter()

    @cache
    def power(e, N):
        # (2 cos(e*pi/D))^N without trigonometric evaluations.
        return terms(((N-2*i)*e, comb(N, i)) for i in range(N+1))

    @cache
    def raw(N):
        return [comb(N, t)*(-1)**(comb(t, k) % 2) for t in range(N+1)]

    def contraction(j, N, a, b):
        # Direct weight-basis evaluation, scaled by D*2^N, and by N for B.
        values = raw(N)
        A = terms((-2*j*t, D*v) for t, v in enumerate(values))
        B = terms((-2*j*t, D*(N-2*t)*v) for t, v in enumerate(values))
        aa, bb = zero, zero
        for e in range(h):
            if a[e] != zero or b[e] != zero:
                t = power(e, N)
                aa = add(aa, mul(a[e], t))
                bb = add(bb, mul(b[e], t))
        require(aa == A and scale(bb, N) == B, k, N, j, "contraction")
        counts["contractions"] += 1

    def peak(j, n):
        a, b = [zero]*h, [zero]*h
        for d in range(1-h, h):
            phase = terms([(n*d, 1)])
            coeff = mul(c[(j+d) % D], phase)
            e = abs(d)
            a[e] = add(a[e], coeff)
            b[e] = add(b[e], mul(coeff, ratios[d]))
        contraction(j, 2*D+n, a, b)
        U, V = squared(a), squared(b)
        require(U.pop(order[0]) == top and order[0] not in V)
        counts["disks"] += 1
        if not V:
            counts["zero_B"] += 1
        if not U:
            counts["zero_U"] += 1
        for base in order[1:]:
            if base in V:
                require(sign(V[base]) == 1)
                if base in U:
                    counts["same_base"] += 1
                return (1, base, 1, V[base]), False
            if base in U:
                return (sign(U[base]), base, 0, U[base]), not V
        return (0, zero, 0, zero), True

    def better(left, right):
        s1, x, a, u = left
        s2, y, b, v = right
        return (s1-s2 or s1*compare(x, y) or s1*(a-b) or compare(u, v))

    def labels(items):
        return " ".join(str(j) for j in items)

    require(len(rows) == 2*D)
    for n, row in enumerate(rows):
        require(len(row) == 11 and row[:3] == list(map(str, (k, D, n))), k, n)
        peaks = {j: peak(j, n) for j in J}
        best = max((x[0] for x in peaks.values()), key=cmp_to_key(better))
        winners = [j for j in J if peaks[j][0] == best]
        zeros = [j for j in J if peaks[j][1]]
        sg, lam, b, dstar = best
        require(row[3:6] == list(map(labels, [J, winners, zeros])), k, n, "rays")
        require(read_poly(row[6], D*D) == top and row[7] == str(sg), k, n, "C2/sign")
        if sg == 0:
            require(row[8:] == ["", "", ""])
            counts["plateau"] += 1
        else:
            require(row[8] == str(b), k, n, "b")
            require(read_poly(row[9], 4) == lam, k, n, "lambda")
            require(read_poly(row[10], D*D) == dstar, k, n, "2Ca")
            counts["positive_b1" if b else "positive_b0" if sg > 0 else "negative_b0"] += 1
        counts["residues"] += 1
        if len(winners) > 1:
            counts["tied_winners"] += 1
    return counts


def read(path):
    with open(path, newline="") as f:
        records = csv.reader(f)
        require(next(records) == "k D n centers winners zero_B C2 sign b lambda twoCa".split())
        blocks = []
        for k in range(2, 33):
            blocks.append((k, [next(records) for _ in range(2 << k.bit_length())]))
        require(next(records, None) is None)
    return blocks


if __name__ == "__main__":
    total = Counter()
    with ProcessPoolExecutor(max_workers=4) as pool:
        for c in pool.map(check_block, read(sys.argv[1])):
            total.update(c)
    print("Verified k = 2 through 32")
    for key, count in sorted(total.items()):
        print(f"{key:>14} {count:5}")

