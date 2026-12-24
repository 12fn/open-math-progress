"""Checks for shortest-unique-substrings. Standard Python only, exact, less than a minute.
A word is a bytes object, one byte per letter. SUS means: a shortest unique substring for some position."""
import random
from itertools import product
from math import log2

errors = 0


def need(ok, text):
    global errors
    if not ok:
        errors += 1
        print("WRONG:", text)


def by_definition(T):
    """All SUSs, straight from the definition."""
    n, count = len(T), {}
    for i in range(n):
        for j in range(i + 1, n + 1):
            count[T[i:j]] = count.get(T[i:j], 0) + 1
    found = set()
    for p in range(n):
        for size in range(1, n + 1):
            here = [(i, i + size) for i in range(max(0, p - size + 1), min(p, n - size) + 1) if count[T[i:i + size]] == 1]
            if here:
                found.update(here)
                break
    return found


def analyse(T):
    """MUSs, heights and the number of SUSs by the formula of Section 2 of PROOF.md."""
    n = len(T)
    order = sorted(range(n), key=lambda i: T[i:i + 600])
    common = []
    for i, j in zip(order, order[1:]):
        c = 0
        while i + c < n and j + c < n and T[i + c] == T[j + c]:
            c += 1
        common.append(c)
    need(max(common, default=0) < 600, "sorting depth")
    first = [None] * (n + 1)                      # shortest unique word that starts at i
    for k, i in enumerate(order):
        size = 1 + max(common[k - 1] if k else 0, common[k] if k < n - 1 else 0)
        if i + size <= n:
            first[i] = size
    mus = [(i, i + first[i]) for i in range(n) if first[i] and (first[i + 1] is None or first[i + 1] >= first[i])]
    height = [n + 1] * n
    for i, j in mus:
        for p in range(i, j):
            height[p] = min(height[p], j - i)
    for p in range(1, n):
        height[p] = min(height[p], height[p - 1] + 1)
    for p in range(n - 2, -1, -1):
        height[p] = min(height[p], height[p + 1] + 1)
    used = sum(any(height[p] == j - i for p in range(i, j)) for i, j in mus)
    changes = sum(a != b for a, b in zip(height, height[1:]))
    need(sum(j - i for i, j in mus) <= (n + 1) * log2(n + 1) + 1e-6, "total length of the MUSs")
    return mus, height, used + changes


# 1. small words
need(len(by_definition(b"abbbc")) == 7, "abbbc")
need(len(by_definition(b"aabaaaabb")) == 10, "aabaaaabb")
rng = random.Random(1)
for _ in range(3000):
    T = bytes(rng.randrange(rng.randint(1, 4)) for _ in range(rng.randint(1, 22)))
    need(analyse(T)[2] == len(by_definition(T)), "formula")
row = [max(len(by_definition(bytes((0,) + w))) for w in product((0, 1), repeat=n - 1) if any(w)) for n in range(2, 11)]
need(row == [2, 3, 4, 5, 6, 7, 8, 10, 10], "two letters, n = 2, ..., 10")
print("1. abbbc has 7 SUSs, aabaaaabb has 10; the formula agrees with the definition on 3000 random words;")
print("   two letters, n = 2, ..., 10: the maximum is", *row)


# 2. counting in binary (Section 3)
def counting(b, v):
    k, T = b * v, bytearray()
    for K in [*range(2 ** k), 0]:
        s = [K >> (k - 1 - i) & 1 for i in range(k)]
        T += bytes(s[:k - v])
        T += bytes(10 + sum(s[i + m * v] << m for m in range(b)) for i in range(v))
        T += bytes(x if b == 2 else x + 2 for x in s[v:])
    return bytes(T)


print("2. counting in binary:")
for b, v in ((2, 2), (2, 3), (2, 4), (3, 2), (3, 3)):
    T = counting(b, v)
    n, sus, letters = len(T), analyse(T)[2], len(set(T))
    need(letters == (6 if b == 2 else 4 + 2 ** b) and n == (2 * b - 1) * v * (2 ** (b * v) + 1), "length")
    need(sus >= (3 * b - 2) * v * (2 ** (b * v) - 2), "bound of Theorem A")
    print(f"   {letters} letters, {n} positions: {sus} SUSs, that is {sus / n:.3f} n; the conjecture allows {n + letters - 2}")


# 3. three letters (Section 4)
def closed_walk(out, start):
    stack, walk = [(start, None)], []
    while stack:
        v = stack[-1][0]
        if out[v]:
            stack.append(out[v].pop())
        else:
            walk.append(stack.pop()[1])
    return walk[-2::-1]


WORDS = [(x, y, z) for y in (0, 1) for x in range(3) for z in range(3) if x != z] + [(x, 2, z) for x in (0, 1) for z in (0, 1)]
PAIRS = [((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (2, 0)), ((1, 2), (2, 1))]
LEFT = {w: (i >> 1, i & 1) for i, pair in enumerate(PAIRS) for w in WORDS if w[:2] in pair}
need(len(LEFT) == 16 and all(sum(w[:2] == p for w in WORDS) == 2 for pair in PAIRS for p in pair), "the 16 triples")
RIGHT = {w: LEFT[w[::-1]] for w in WORDS}
FIRST = {w: (w[1],) for w in product((0, 1), repeat=3)}
M1, M2 = (0, 2, 2, 2, 2, 0), (0, 0, 2, 2, 2, 0)


def three(m):
    k, tags = 4 * m - 1, []
    for t in product(FIRST, *[WORDS] * (m - 1)):
        letters = sum(t, ())
        signs = tuple(x for i, x in enumerate(letters) if i % 3 != 1)
        psi = FIRST[t[0]] + sum((LEFT[w] for w in t[1:]), ())
        phi = FIRST[t[0]] + sum((RIGHT[w] for w in t[1:]), ())
        tags.append((letters, psi, phi, psi + signs, signs + phi))
    need(len(tags) == 2 ** k, "number of tags")
    for j in range(k + 1):
        F, E = {}, {}
        for t in tags:
            F[t[3][:j]] = F.get(t[3][:j], 0) + 1
            E[t[4][k - j:]] = E.get(t[4][k - j:], 0) + 1
        need(set(F.values()) == set(E.values()) == {2 ** (k - j)} and len(F) == len(E) == 2 ** j, "branching")
    out = {}
    for i in range(1, k):
        for e in {t[4][i:] for t in tags}:
            for f in {t[3][:i] for t in tags}:
                out.setdefault((i, e, f[:-1]), []).append(((i + 1, e[1:], f), None))
    for j, t in enumerate(tags):
        out.setdefault((k, (), t[3][:-1]), []).append(((1, t[4][1:], ()), j))
    total = sum(map(len, out.values()))
    walk = closed_walk(out, (1, tags[0][4][1:], ()))
    turn = [j for j in walk if j is not None]
    need(len(walk) == total and sorted(turn) == list(range(2 ** k)), "closed walk")
    T = bytearray()
    for a, b in zip(turn, turn[1:] + turn[:1]):
        bits = tags[a][2] + tags[b][1]
        T += bytes(M1 + tags[a][0] + M2)
        T += bytes(x for i in range(0, 4 * m - 2, 2) for x in (bits[i], 2, bits[i + 1]))
    return bytes(T) + bytes(M1 + tags[turn[0]][0] + M2)


print("3. three letters:")
for m in (1, 2, 3):
    T = three(m)
    n, sus = len(T), analyse(T)[2]
    need(set(T) == {0, 1, 2} and n == 2 ** (4 * m - 1) * (9 * m + 9) + 3 * m + 12, "length")
    need(sus >= (10 * m - 6) * (2 ** (4 * m - 1) - 2), "bound of Theorem B")
    print(f"   m = {m}, {n} positions: {sus} SUSs; the conjecture allows {n + 1}")


# 4. two letters (Section 6). The classes are chosen one by one, and every choice is tested directly.
def two(k):
    full = 2 ** k - 1

    def R(x):
        return (x << 1 & full) | x >> (k - 1)

    def D(x):
        return R(x) ^ 1

    def cycles(f):
        name, lists = {}, []
        for x in range(2 ** k):
            if x not in name:
                c = []
                while x not in name:
                    name[x] = len(lists)
                    c.append(x)
                    x = f(x)
                lists.append(c)
        return name, lists

    (rn, rl), (dn, dl) = cycles(R), cycles(D)

    def join(S, mark, extra):
        up = list(range(len(rl) + len(dl)))

        def top(a):
            while up[a] != a:
                up[a] = up[up[a]]
                a = up[a]
            return a
        switch = set()
        for x in range(2 ** k):
            if rn[x] in S or (dn[x] in mark and x != mark[dn[x]] ^ full and x not in extra):
                continue
            a, b = top(rn[x]), top(len(rl) + dn[x])
            if a != b:
                up[a] = b
                switch.add(x)
        return switch if len(switch) == len(rl) - len(S) + len(dl) - 1 else None
    S, mark, extra = set(), {}, set()
    switch = join(S, mark, extra)
    for c in rng.sample(rl, len(rl)):
        ds = [dn[x] for x in c]
        if len(c) < k or len(set(ds)) < k or any(d in mark for d in ds):
            continue
        new = S | {rn[c[0]]}, {**mark, **dict(zip(ds, c))}, extra | {D(c[0] ^ full)}
        trial = join(*new)
        if trial is not None:
            (S, mark, extra), switch = new, trial
    T, x, on_r = bytearray(k), 0, True
    for _ in range(2 ** (k + 1) - k * len(S)):
        x = R(x) if on_r else D(x)
        T.append(x & 1)
        if x in switch:
            on_r = not on_r
        need(not (on_r and rn[x] in S), "a removed arrow is used")
    need(x == 0, "closed walk")
    return bytes(T), len(S)


print("4. two letters:")
for k in (8, 9, 10, 11):
    T, s = two(k)
    n, sus = len(T), analyse(T)[2]
    need(sus == 2 ** (k + 1) and n == 2 ** (k + 1) - k * s + k, "Theorem C")
    if k == 9:
        for m in (1, 2, 30):
            need(analyse(T + bytes(m))[2] >= sus + m - 2, "zeros at the end")
    print(f"   k = {k}, {s} classes, {n} positions: {sus} SUSs")

# 5. the inequality of Section 7
for i in range(1, 200):
    w = i / 200
    for j in range(0, 60):
        u, y = 1 - w * w, j / 10
        alpha, gamma = (1 - w) / (2 * w * (1 + w)), 1 - 1 / (2 * w)
        need(abs(alpha * y * y + gamma * (2 * y - u) - (y - u) - alpha * (y - 1 - w) ** 2) < 1e-9, "identity")
        need(abs(alpha + gamma - w / (1 + w)) < 1e-9, "sum")
print("5. the identity of Section 7 holds at", 199 * 60, "points")

# 6. planted errors
T, bad = counting(2, 3), 0
bad += analyse(T[9:18] * 60)[2] < len(T)                                    # one block repeated
bad += analyse(bytes(rng.randrange(6) for _ in T))[2] < len(T)              # a random word
S = [T[9 * K:9 * K + 9] for K in range(64)]
rng.shuffle(S)
bad += analyse(b"".join(S))[2] < 12 * 62                                    # blocks in random order
need(bad == 3, "planted errors")
print("6.", bad, "planted errors are caught")
print("ALL TESTS PASS" if not errors else f"{errors} ERRORS")
raise SystemExit(errors > 0)
