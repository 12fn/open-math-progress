"""Checks for README.md. Standard library only, whole numbers only. Tests, not a proof.
Stops with a message at the first failure."""
import sys
from itertools import permutations


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def rearrangements(n, L):
    """Straight from the definition: all orders of the L digits, each number once, sorted."""
    return sorted({int("".join(p), 2) for p in permutations(format(n, f"0{L}b"))})


def classes(L):
    """The same lists faster: the numbers below 2^L, sorted, grouped by the number of ones."""
    c = [[] for _ in range(L + 1)]
    for x in range(2 ** L):
        c[bin(x).count("1")].append(x)
    return c


def goal(L):
    m = L // 2
    if L % 2 == 0:
        return {2 ** L - 3 * 2 ** m + 1}
    return {2 ** L - 7 * 2 ** m + 2 ** (m - 2) + 1, 2 ** L - 7 * 2 ** m + 10 * 2 ** (m - 2) + 1}


# 1. the definition
for L in range(2, 8):
    c = classes(L)
    for n in range(2 ** L):
        need(rearrangements(n, L) == c[bin(n).count("1")], f"rearrangements of {n}, L = {L}")
print("1. Lists of rearrangements: from the definition for 2 to 7 digits")

# 2. the example of the page
n, out = 32, []
for _ in range(3):
    r = rearrangements(n, 6)
    out.append(f"{r[-2]:06b} - {r[1]:06b} = {r[-2] - r[1]:06b}")
    n = r[-2] - r[1]
need(out == ["010000 - 000010 = 001110", "110100 - 001011 = 101001", "110100 - 001011 = 101001"], "the example")
print("2. Example:", "; ".join(out))

# 3. the conjecture for every number with exactly L digits, by the sorted lists
for L in range(6, 17):
    c, g, m, exc, most = classes(L), goal(L), L // 2, [], 0
    step = lambda x: (lambda v: v[-2] - v[1])(c[bin(x).count("1")])
    need({step(x) for x in g} == g and all((step(x) == x) == (L % 2 == 0) for x in g), f"fixed point or loop, L = {L}")
    for n in range(2 ** (L - 1), 2 ** L):
        if len(c[bin(n).count("1")]) < 2:
            exc.append(n)
            continue
        x, t = n, 0
        while x not in g:
            x, t = step(x), t + 1
            need(t < 50, f"{n} does not reach the goal, L = {L}")
        most = max(most, t)
    need(exc == [2 ** L - 1], f"exceptions for L = {L}: {exc}")
    need(most <= m - 1, f"{most} steps for L = {L}")
print("3. The conjecture: true for every number with 6 to 16 digits except 11...1, after at most m - 1 steps")

# 4. the formula and the table, as words
rows = [0] * 4
for L in range(6, 61):
    for k in range(1, L):
        z = L - k
        a, b = "1" * (k - 1) + "01" + "0" * (z - 1), "0" * (z - 1) + "10" + "1" * (k - 1)
        K = int(a, 2) - int(b, 2)
        need(K == 2 ** L + 1 - 3 * (2 ** (k - 1) + 2 ** (z - 1)), f"formula, L = {L}, k = {k}")
        s, t = min(k, z), max(k, z)
        d = t - s
        if s == 1:
            r, w, ones, new = 3, "00" + "1" * (L - 3) + "0", L - 3, abs(L - 6)
        elif d == 0:
            r, w, ones, new = 0, "1" * (s - 2) + "010" + "0" * (s - 2) + "1", t, 0
        elif d == 1:
            r, w, ones, new = 1, "1" * (s - 2) + "0111" + "0" * (s - 2) + "1", t + 1, 3
        else:
            r, w, ones, new = 2, "1" * (s - 1) + "00" + "1" * (d - 2) + "01" + "0" * (s - 2) + "1", t - 1, d - 2
        rows[r] += 1
        need(format(K, f"0{L}b") == w, f"word, L = {L}, k = {k}")
        need(w.count("1") == ones and abs(2 * ones - L) == new, f"ones or new d, L = {L}, k = {k}")
print("4. The formula and the four rows of the table: 6 to 60 digits, rows used", rows)

# 5. the remarks
c = classes(4)
fix = [n for n in range(16) if len(c[bin(n).count("1")]) > 1 and c[bin(n).count("1")][-2] - c[bin(n).count("1")][1] == n]
need(fix == [2, 5], "fixed points for 4 digits")
for L in range(6, 14):                                      # other reading: zeros in front are dropped
    bad = []
    for n in range(2 ** (L - 1), 2 ** L):
        x, t = n, 0
        while x not in goal(L) and t < 50 and x > 0 and "0" in bin(x)[2:]:
            q = x.bit_length()
            k = bin(x).count("1")
            x, t = 2 ** q + 1 - 3 * (2 ** (k - 1) + 2 ** (q - k - 1)), t + 1
        if x not in goal(L):
            bad.append(n)
    need(len(bad) == L + 1 and bad[0] == 2 ** (L - 1), f"dropped zeros, L = {L}")
print("5. Four digits: fixed points 0010 and 0101. If zeros in front are dropped: L + 1 exceptions for L = 6 to 13")
print("ALL TESTS PASS")
