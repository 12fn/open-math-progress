"""WWW 2010, equations 8 to 12 with all effective weights one."""

from itertools import combinations, permutations, product


def evaluate(p, c, q):
    I = range(len(p))

    def D(i, j):
        return 0 if i == j else q if c[i] != c[j] else 1

    K = sum(D(i, j) for i, j in combinations(I, 2) if p[i] > p[j])

    def raw(s):
        return [
            sum(D(i, j) for j in I if s[j] <= s[i]) - sum(D(i, j) for j in I if j <= i)
            for i in I
        ]

    r = raw(p)
    assert r == raw(tuple(map(p.index, I)))
    return K, sum(map(abs, r)), r


def find():
    for n in range(3, 7):
        for p in permutations(range(n)):
            if p != tuple(map(p.index, range(n))):
                continue
            for tail in product((0, 1), repeat=n - 1):
                c = (0,) + tail
                k, f, b = evaluate(p, c, 101)
                if k > f:
                    print(n, tuple(i + 1 for i in p), c, k, f, b)
                    return


find()
for m in [2, 3, 8, 16, 32]:
    p = [2 * m + 1] + [j for i in range(1, 2 * m, 2) for j in (i + 1, i)] + [0]
    q = 101
    k, f, _ = evaluate(p, [i % 2 for i in range(len(p))], q)
    assert (k, f) == ((3 * m + 1) * q + 2 * m, 2 * (m + 1) * q + 4 * m)
    print(m, k, f)
