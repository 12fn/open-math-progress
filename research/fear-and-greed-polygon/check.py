"""Tests for the page on the polygon of fear and greed values. Standard library only.

Everything is exact (integers and fractions). A set of other players is a bit mask: bit j stands for player j + 1.
f[x] is the loss when exactly the players in the set x cooperate.
Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import sys
from fractions import Fraction as F
from itertools import permutations


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def pairs(f):
    """All (f(x), f(y)) with x a proper subset of y."""
    S = len(f)
    return [(f[x], f[y]) for x in range(S) for y in range(S) if x != y and x & y == x]


def pairs_by_definition(n, U):
    """Definition 4 of the paper, word by word. U[action][s] with action 0 = defect, 1 = cooperate, for one player.
    s is the set of the cooperating others. K is a proper subset of the others with fixed actions, J is the rest."""
    full = (1 << (n - 1)) - 1
    A = max(map(max, U)) - min(map(min, U))
    loss = [F(U[0][s] - U[1][s]) / A for s in range(full + 1)]
    out = []
    for K in range(full):                               # K = full is not allowed, J must not be empty
        J = full & ~K
        for sigma in range(full + 1):
            if sigma & ~K == 0:                         # sigma: the members of K who cooperate
                out.append((loss[sigma], loss[sigma | J]))
    need(len(out) == 3 ** (n - 1) - 2 ** (n - 1), "number of pairs, equation (18) of the paper")
    need(all(-1 <= t <= 1 for p in out for t in p), "losses between -1 and 1")
    return out, A


def turn(a, b, c):
    """Positive for a left turn at b."""
    return (b[0] - a[0]) * (c[1] - b[1]) - (b[1] - a[1]) * (c[0] - b[0])


def hull(P):
    """The corners of the convex hull, counterclockwise, tested afterwards."""
    P = sorted(set(P))
    def half(Q):
        H = []
        for p in Q:
            while len(H) > 1 and turn(H[-2], H[-1], p) <= 0:
                H.pop()
            H.append(p)
        return H[:-1]
    H = half(P) + half(P[::-1])
    k = len(H)
    need(k > 2 and len(set(H)) == k, "hull: a polygon")
    need(all(turn(H[i - 2], H[i - 1], H[i]) > 0 for i in range(k)), "hull: a left turn at every corner")
    need(all(turn(H[i - 1], H[i], p) >= 0 for i in range(k) for p in P), "hull: all pairs are inside")
    return H


def game(n, f):
    """Payoffs f/2 for defecting and -f/2 for cooperating give the losses f/A with A = max |f|. Returns the hull."""
    need(len(f) == 2 ** (n - 1), "number of values")
    U = [[F(v) / 2 for v in f], [-F(v) / 2 for v in f]]
    P, A = pairs_by_definition(n, U)
    need(A == max(abs(v) for v in f), "range of the payoffs")
    need(sorted((a * A, b * A) for a, b in P) == sorted(pairs(f)), "pairs = (f(x), f(y)) with x a proper subset of y")
    return hull(pairs(f))


# ---------- Part 1: three players, the sample game of the paper (Fig 5), losses times 5 ----------
H = game(3, [2, 3, -3, -1])
need(len(H) == 4, "sample game of the paper")
print("n = 3, sample game of the paper:", len(H), "corners", H)

# ---------- Part 2: five players, 16 corners ----------
f5 = [-1, 6, -7, 11, 8, 10, -10, -8, 0, -12, 12, 1, -11, 7, -6, 0]
H = game(5, f5)
print("n = 5: %d pairs, %d corners, conjectured bound 12" % (len(pairs(f5)), len(H)))
need(len(H) == 16, "16 corners")
corners = [(-12, 0), (-11, -6), (-10, -8), (-7, -10), (-1, -12), (6, -12), (8, -11), (11, -8), (12, -6), (12, 1), (10, 7),
           (8, 10), (6, 11), (0, 12), (-7, 12), (-12, 7)]
need(H == corners, "the corners as printed on the page")
print("   corners", " ".join("(%d,%d)" % p for p in H))
print("   steps  ", " ".join("(%d,%d)" % (H[(i + 1) % 16][0] - H[i][0], H[(i + 1) % 16][1] - H[i][1]) for i in range(16)))
print("   table: set x, f(x), least and greatest f(y) for larger sets y (* corner)")
for v, x in sorted((v, x) for x, v in enumerate(f5) if x != 15):
    up = [f5[y] for y in range(16) if y != x and x & y == x]
    name = "".join(str(j + 1) for j in range(4) if x >> j & 1) or "-"
    print("   %5s %4d %4d%1s %4d%1s" % (name, v, min(up), "*" * ((v, min(up)) in H), max(up), "*" * ((v, max(up)) in H)))

# ---------- Part 3: two larger examples found by a search ----------
f6 = [-50305, 15017, -36729, 63884, -102084, -117638, 94694, 102661, -20486, 70369, -127839, -81561, 81500, -66099, -37646,
      -19141, -93274, -67819, -126092, -86623, 47713, -98849, 65700, 92512, 71934, 110456, -79437, 75923, 108035, 17284, -645,
      19584]
f7 = [-212837, 288124, -293354, 572145, 236154, 489064, -181143, -164686, -80513, -534117, -373876, -941935, -592516, 976727,
      921904, -420930, -494516, 343540, -874563, -244630, 734688, -375285, 859542, -724242, -94846, -702790, 810335, 808597,
      -912025, 519362, -577083, -330953, -204197, -517125, 67677, 967148, -392126, -950272, -965189, 584915, -76670, 993662,
      -965419, 49335, 458665, -139412, 282530, 132168, 353470, 988790, 280309, -298829, 157203, 370419, 758099, -140024,
      -959203, -124027, 672289, 198754, -244246, 233647, 674825, 45141]
for n, f, k in ((6, f6, 27), (7, f7, 41)):
    need(len(game(n, f)) == k, "example with %d corners" % k)
    print("n = %d: an example with %d corners, conjectured bound %d, general construction %d" % (n, k, 4 * n - 8, 2 ** (n - 2) + 4))


# ---------- Part 4: the general construction with 2^(n-2) + 4 corners ----------
def arc(n):
    """Larger sets first, rational points of the unit circle, angle from 0 to 90 degrees. The player z is the last bit."""
    N = 2 ** (n - 2)
    order = sorted(range(N), key=lambda x: (-bin(x).count("1"), x))
    f, circle = [None] * (2 * N), [None] * N
    for i, x in enumerate(order):
        t = F(i, N - 1)
        c, s = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
        need(c * c + s * s == 1, "point of the circle")
        f[x], f[x | N], circle[x] = -c, 1 + s, (c, s)
    return f, circle


for n in range(4, 10):
    f, circle = arc(n)
    N = 2 ** (n - 2)
    if n <= 7:                                          # the inequality of the proof, for every x and every pair
        for x in range(N):
            c, s = circle[x]
            need(-c * f[x] + s * f[x | N] == 1 + s, "value of L at p_x")
            for u in range(2 * N):
                for v in range(2 * N):
                    if u != v and u & v == u and (u, v) != (x, x | N):
                        need(-c * f[u] + s * f[v] < 1 + s, "the pair p_x is the only maximum of L")
        H = game(n, f)
    else:
        H = hull(pairs(f))
    need(len(H) == N + 4, "number of corners of the construction")
    need(set(H) >= {(f[x], f[x | N]) for x in range(N)}, "every p_x is a corner")
    need(sum(q[1] == -1 for q in H) == 2 and sum(q[0] == 2 for q in H) == 2, "the four other corners")
    need(len(H) <= 2 ** n - n - 1 and (len(H) > 4 * (n - 2) or n < 6), "bounds")
    print("construction, n = %d: %d corners = 2^(n-2) + 4, conjectured bound %d" % (n, len(H), 4 * (n - 2)))


# ---------- Part 5: the exact maximum for n = 3 and n = 4 ----------
def undominated(P):
    """Pairs of numbers that no other pair beats or equals in both coordinates, for at least one of the four sign patterns."""
    out = set()
    for sx in (1, -1):
        for sy in (1, -1):
            best = -99
            for a, b in sorted(P, key=lambda q: (-sx * q[0], -sy * q[1])):
                if sy * b > best:
                    best = sy * b
                    out.add((a, b))
    return len(out)


for n, expected in ((3, 4), (4, 8)):
    S = 2 ** (n - 1)
    index = [(x, y) for x in range(S) for y in range(S) if x != y and x & y == x]
    top, count = 0, 0
    for p in permutations(range(S)):
        top, count = max(top, undominated([(p[x], p[y]) for x, y in index])), count + 1
    need(top == expected, "maximum over all orders")
    print("n = %d: at most %d undominated pairs in all %d orders of the %d values" % (n, top, count, S))
need(len(hull(pairs(arc(4)[0]))) == 8, "8 corners for n = 4")

# ---------- Part 6: payoffs that depend only on the number of cooperating others ----------
seed = 1
for n in range(3, 9):
    top = 0
    for _ in range(400):
        h = []
        while len(h) < n:
            seed = seed * 1103515245 % (2 ** 31 - 1)
            if seed not in h:
                h.append(seed)
        f = [h[bin(x).count("1")] for x in range(2 ** (n - 1))]
        P = sorted(set(pairs(f)))
        need(len(P) == n * (n - 1) // 2, "number of different pairs")
        top = max(top, len(hull(P)))
    need(top <= 2 * n - 3 <= 4 * (n - 2), "bound for symmetric payoffs")
    print("symmetric payoffs, n = %d: at most %d corners in 400 random examples, proved bound %d" % (n, top, 2 * n - 3))
print("ALL TESTS PASS")
