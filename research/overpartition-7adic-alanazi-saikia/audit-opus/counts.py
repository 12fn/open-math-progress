#!/usr/bin/env python3
"""Independent numerical check of Conjecture 7.2 (Alanazi-Saikia).

P(N) = #overpartitions of N, no part divisible by 7, no overlined part divisible by 4.

Method A (definition): brute-force enumeration of overpartitions for tiny N.
Method B (combinatorial product, exact integers): prod_{7 !| j} (1+q^j)^{[4 !| j]} / (1-q^j),
          up to N_A = 4*7^3*6 + 10.
Method C (eta product, residues mod 7^K, Kronecker substitution): own derivation
          sum P(n) q^n = f2 f4 f7^2 f56 / (f1^2 f8 f14 f28), up to N_C; cross-checked against B.
"""
import sys, time
from itertools import combinations

def v7(x):
    if x == 0:
        return 99
    c = 0
    while x % 7 == 0:
        x //= 7; c += 1
    return c

# ---------- Method A: brute force enumeration ----------
def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield []
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p):
            yield [p] + rest

def brute(n):
    tot = 0
    for lam in partitions(n):
        if any(p % 7 == 0 for p in lam):
            continue
        distinct = set(lam)
        # each distinct part may have its first occurrence overlined, unless 4 | part
        free = sum(1 for p in distinct if p % 4 != 0)
        tot += 2 ** free
    return tot

# ---------- Method B: product, exact ----------
def product_exact(N):
    a = [0] * (N + 1)
    a[0] = 1
    for j in range(1, N + 1):
        if j % 7 == 0:
            continue
        # multiply by 1/(1-q^j)
        for m in range(j, N + 1):
            a[m] += a[m - j]
        if j % 4 != 0:
            # multiply by (1+q^j)
            for m in range(N, j - 1, -1):
                a[m] += a[m - j]
    return a

# ---------- Method C: eta product mod M via Kronecker substitution ----------
def partition_numbers_mod(N, M):
    p = [0] * (N + 1)
    p[0] = 1
    pent = []
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        if g1 > N:
            break
        s = 1 if k % 2 else -1
        pent.append((g1, s))
        g2 = k * (3 * k + 1) // 2
        if g2 <= N:
            pent.append((g2, s))
        k += 1
    for n in range(1, N + 1):
        t = 0
        for g, s in pent:
            if g > n:
                break
            t += s * p[n - g]
        p[n] = t % M
    return p

def euler_mod(N, M):
    f = [0] * (N + 1)
    k = 0
    while True:
        done = True
        for kk in ((k,) if k == 0 else (k, -k)):
            g = kk * (3 * kk - 1) // 2
            if g <= N:
                f[g] = (f[g] + (-1) ** (kk % 2)) % M
                done = False
        if done and k > 0:
            break
        k += 1
    return f

def dilate(s, d, N):
    out = [0] * (N + 1)
    for i, x in enumerate(s):
        if i * d > N:
            break
        out[i * d] = x
    return out

def kmul(a, b, N, M):
    bits = 2 * M.bit_length() + (N + 1).bit_length() + 1
    nb = (bits + 7) // 8
    A = int.from_bytes(b"".join(x.to_bytes(nb, "little") for x in a[:N + 1]), "little")
    B = int.from_bytes(b"".join(x.to_bytes(nb, "little") for x in b[:N + 1]), "little")
    C = (A * B).to_bytes(nb * (2 * N + 3), "little")
    return [int.from_bytes(C[i * nb:(i + 1) * nb], "little") % M for i in range(N + 1)]

def product_mod(N, M):
    p = partition_numbers_mod(N, M)
    f = euler_mod(N, M)
    num = [(2, 1), (4, 1), (7, 2), (56, 1)]
    den = [(1, 2), (8, 1), (14, 1), (28, 1)]
    res = [1] + [0] * N
    for d, e in num:
        fd = dilate(f, d, N)
        for _ in range(e):
            res = kmul(res, fd, N, M)
    for d, e in den:
        pd = dilate(p, d, N)
        for _ in range(e):
            res = kmul(res, pd, N, M)
    return res

if __name__ == "__main__":
    out = []
    def say(*x):
        s = " ".join(str(y) for y in x)
        print(s); out.append(s); sys.stdout.flush()

    # A vs B
    t = time.time()
    NA = 4 * 7**3 * 6 + 10
    exact = product_exact(NA)
    say(f"[B] exact product up to N={NA} in {time.time()-t:.1f}s; first terms", exact[:12])
    for n in range(0, 23):
        assert brute(n) == exact[n], n
    say("[A] brute-force enumeration agrees with product for N=0..22")

    # congruence check on exact values
    say("[B] exact check, k=1..3, all n with 4*7^k(n+1)-1 <= %d" % NA)
    for k in (1, 2, 3):
        mod_e = 1 + k // 2
        vals = []
        n = 0
        while 4 * 7**k * (n + 1) - 1 <= NA:
            vals.append(v7(exact[4 * 7**k * (n + 1) - 1])); n += 1
        bad = [i for i, v in enumerate(vals) if v < mod_e]
        say(f"  k={k}: n=0..{n-1} ({n} values), claimed exponent {mod_e}, failures {bad}, "
            f"min v7 = {min(vals)}, #n with v7 == {mod_e}: {sum(v == mod_e for v in vals)}, "
            f"first n with v7=={mod_e}: {vals.index(min(vals))}")

    # Method C to larger range
    K = 12
    M = 7**K
    NC = int(sys.argv[1]) if len(sys.argv) > 1 else 4 * 7**4 * 12
    t = time.time()
    res = product_mod(NC, M)
    say(f"[C] eta-product mod 7^{K} up to N={NC} in {time.time()-t:.1f}s")
    assert all((exact[i] - res[i]) % M == 0 for i in range(NA + 1))
    say(f"[C] agrees with exact product mod 7^{K} for N <= {NA}")
    for k in (1, 2, 3, 4, 5):
        mod_e = 1 + k // 2
        vals = []
        n = 0
        while 4 * 7**k * (n + 1) - 1 <= NC:
            vals.append(v7(res[4 * 7**k * (n + 1) - 1]) if res[4 * 7**k * (n + 1) - 1] else 99); n += 1
        if not vals:
            continue
        bad = [i for i, v in enumerate(vals) if v < mod_e]
        say(f"  k={k}: n=0..{n-1}, claimed exponent {mod_e}, failures {bad}, min v7 = {min(vals)}, "
            f"v7 list (first 30) = {vals[:30]}")
    # other residue classes sanity: does 4*7^k s - 1 just inherit trivially? check a non-progression
    vals = [v7(res[4 * 49 * s + 3]) for s in range(1, 30)]
    say("  control (N=196s+3, not in progression), v7 list:", vals)
    open("counts.txt", "w").write("\n".join(out) + "\n")
