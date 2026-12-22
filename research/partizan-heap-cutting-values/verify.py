"""Values of heaps, computed from the rules and compared with the theorem.
A c-cut splits one heap into c+1 nonempty heaps. Left has the cut 1, Right has the cuts in B.
All values are canonical forms; two games are equal exactly when these are the same object."""
import sys
sys.setrecursionlimit(10**6)
games, index, le_memo, add_memo = [], {}, {}, {}


def make(left, right):
    key = (tuple(sorted(left)), tuple(sorted(right)))
    if key not in index:
        index[key] = len(games)
        games.append(key)
    return index[key]


def le(a, b):
    """a <= b: no Left option of a is >= b, and no Right option of b is <= a."""
    if (a, b) not in le_memo:
        le_memo[a, b] = (not any(le(b, x) for x in games[a][0])
                         and not any(le(y, a) for y in games[b][1]))
    return le_memo[a, b]


def canon(left, right):
    """Canonical form of {left | right}; all options are already canonical."""
    left, right = set(left), set(right)
    while True:
        left = {x for x in left if not any(y != x and le(x, y) for y in left)}
        right = {x for x in right if not any(y != x and le(y, x) for y in right)}
        me = make(left, right)
        for x in sorted(left):                      # reversible Left options
            back = next((y for y in games[x][1] if le(y, me)), None)
            if back is not None:
                left = left - {x} | set(games[back][0])
                break
        else:
            for x in sorted(right):                 # reversible Right options
                back = next((y for y in games[x][0] if le(me, y)), None)
                if back is not None:
                    right = right - {x} | set(games[back][1])
                    break
            else:
                return me


def add(a, b):
    a, b = min(a, b), max(a, b)
    if (a, b) not in add_memo:
        (al, ar), (bl, br) = games[a], games[b]
        add_memo[a, b] = canon({add(x, b) for x in al} | {add(a, x) for x in bl},
                               {add(x, b) for x in ar} | {add(a, x) for x in br})
    return add_memo[a, b]


zero = make([], [])
star = canon({zero}, {zero})
down = canon({star}, {zero})
up = canon({zero}, {star})
assert add(star, star) == zero == add(up, down)
downs = [zero]


def formula(n, d, stars=True):
    """floor((n-1)/d) downs, plus star for n even. d = None means: no even cut."""
    q = (n - 1) // d if d else 0
    while len(downs) <= q:
        downs.append(add(downs[-1], down))
    return add(downs[q], star) if stars and n % 2 == 0 else downs[q]


def heaps(B, N, A=(1,)):
    """Values of the heaps 1..N. split[m][n]: all values of n tokens in m heaps."""
    top = max(max(A), max(B)) + 1
    split = [[set() for _ in range(N + 1)] for _ in range(top + 1)]
    value = [None] * (N + 1)
    for n in range(1, N + 1):
        for m in range(2, min(top, n) + 1):
            for first in range(1, n - m + 2):
                split[m][n] |= {add(value[first], v) for v in split[m - 1][n - first]}
        value[n] = canon(set().union(*(split[c + 1][n] for c in A if c < n)),
                         set().union(*(split[c + 1][n] for c in B if c < n)))
        split[1][n] = {value[n]}
    return value


def first_failure(value, d, stars=True):
    return next((n for n in range(1, len(value)) if value[n] != formula(n, d, stars)), None)


N, total = 60, 0
print("Conjecture 12: Right has 1, 2k and further cuts >= 2k")
for k in range(1, 7):
    d = 2 * k
    lists = [(), (d + 1,), (d + 2, d + 3), tuple(range(d + 1, 15))]
    for more in lists:
        assert first_failure(heaps({1, d, *more}, N), d) is None
        total += N
print("  k = 1..6, four lists each, n <= 60:", total, "heaps agree")

print("The theorem: any Right list with 1 in it")
total = 0
for mask in range(1 << 10):
    B = {1} | {c for i, c in enumerate(range(2, 12)) if mask >> i & 1}
    d = min((c for c in B if c % 2 == 0), default=None)
    assert first_failure(heaps(B, 30), d) is None
    total += 30
print("  all 1024 lists with further cuts from 2..11, n <= 30:", total, "heaps agree")

print("Wrong formulas must be refused. First heap where they fail:")
v = heaps({1, 4}, N)
for text, d, stars, want in [("Right 1,4, period 2 instead of 4", 2, True, 3),
                             ("Right 1,4, period 5 instead of 4", 5, True, 5),
                             ("Right 1,4, period 6 instead of 4", 6, True, 5),
                             ("Right 1,4, no downs at all", None, True, 5),
                             ("Right 1,4, stars left out", 4, False, 2)]:
    n = first_failure(v, d, stars)
    assert n == want
    print("  %-36s n = %d" % (text, n))
print("Wrong hypotheses must be refused too:")
for text, value, d, want in [("Right 4 only (no cut 1)", heaps({4}, 12), 4, 2),
                             ("Left 1,2, Right 1,4", heaps({1, 4}, 12, (1, 2)), 4, 3)]:
    n = first_failure(value, d)
    assert n == want
    print("  %-36s n = %d" % (text, n))
print("ALL CHECKS PASS")
