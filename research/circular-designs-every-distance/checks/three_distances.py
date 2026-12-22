"""Finite inputs of three-distances-explicit.md, sections 1 to 3. Python 3 standard library.

Default run: rows, windows, the table for the field of order 25, the 24 marked
blocks and the switch, followed by one complete attachment on 650 letters.
"""
from collections import Counter
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
LAM = (1, 4, 12, 13, 17, 18)
FAST = tuple(range(6))
SAVED = tuple(range(6, 12))
INF = 25
CROSSES = [(i, j+3) for i in range(3) for j in range(i+1)]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read_ints(name):
    return tuple(map(int, (HERE / name).read_text().split()))


def check_word(w, n, equal_pairs=False):
    """Every ordered pair of different letters once at distances 1, 2, 3."""
    want = {(a, b) for a in range(n) for b in range(n) if equal_pairs or a != b}
    require(len(w) == len(want), ("length", n))
    for d in (1, 2, 3):
        require({(w[i], w[(i+d) % len(w)]) for i in range(len(w))} == want, ("pairs", n, d))


def read_rows():
    rows = {}
    for line in (HERE / "rows.txt").read_text().splitlines():
        n, *r = map(int, line.split())
        require(len(r) == n-1, ("row length", n))
        rows[n] = r
    require(sorted(rows) == list(range(17, 34)), "row orders")
    return rows


def develop(n, r):
    h = n-1
    return tuple(x for t in range(h) for x in [h]+[(u+t) % h for u in r])


def row_words():
    words = {}
    for n, r in read_rows().items():
        w = develop(n, r)
        check_word(w, n)
        require(len(set(w[:6])) == 6, ("first six", n))
        require(len(set(w[n:n+6])) == 6, ("six from position n", n))
        match(w, SAVED)   # two disjoint windows with twelve different letters
        words[n] = w
    return words


def strong_windows():
    w = read_ints("strong.txt")
    check_word(w, 27, equal_pairs=True)
    good = sum(len(set(w[i:i+6])) == 6 for i in range(0, len(w)-5, 6))
    require(good >= 5, "strong windows")
    return good


# A digit code is a + 5b for the field element a + bT, with T^2 = 2.
def plus(x, y, p=5):
    return (x % p + y % p) % p + p * ((x // p + y // p) % p)


def times(x, y, p=5):
    b, a = divmod(x, p)
    d, c = divmod(y, p)
    return (a*c+2*b*d) % p + p*((a*d+b*c) % p)


def point(k, s):
    y, x = divmod(k, 25)
    return y if s == INF else plus(x, times(s, y))


def cycle(P, size):
    require(sorted(P) == list(range(size)), "permutation")
    order, k = [], 0
    for _ in range(size):
        order.append(k)
        k = P[k]
    require(k == 0 and len(set(order)) == size, "single orbit")
    return order


def check_join(P):
    order = cycle(P, 625)
    for i, j in CROSSES:
        seen = {(point(k, i), point(P[k], j)) for k in range(625)}
        require(seen == set(product(range(25), repeat=2)), ("projection", i, j))
    return order


def join_data():
    numbers = read_ints("p25.txt")
    require(numbers[:6] == FAST, "direction header")
    P = numbers[6:]
    return P, check_join(P)


def reciprocal(x):
    return INF if x == 0 else next(y for y in range(1, 25) if times(x, y) == 1)


def mark(t):
    t2 = times(t, t)
    t4 = times(t2, t2)
    k = reciprocal(t) + 25*t4
    return k, tuple(reciprocal(times(t, plus(lam, times(4, t4)))) for lam in LAM)


def Q(t):
    return plus(plus(t % 5, times(14, t // 5)), 23)


def match(w, second):
    """Rotate and rename the word so that FAST starts at 0 and second at j."""
    require(len(set(second)) == 6, "repeated direction")
    n = len(set(w))
    for i in range(n):
        v = w[i:] + w[:i]
        a = v[:6]
        if len(set(a)) != 6:
            continue
        for j in range(6, len(w)-5):
            b = v[j:j+6]
            if len(set(b)) != 6:
                continue
            rename = dict(zip(a+b, FAST+second))
            if tuple(rename[x] for x in a+b) != FAST+second:
                continue
            if len(set(rename.values())) != len(rename):
                continue
            free = sorted(set(range(n))-set(rename.values()))
            rename.update(zip(sorted(set(w)-set(rename)), free))
            out = tuple(rename[x] for x in v)
            require(set(out) == set(range(n)), "renaming")
            require(out[:6] == FAST and out[j:j+6] == second, "match")
            return out, j, i
    raise ValueError(("failed window match", n, second))


def check_switch(words, order):
    rows = [tuple((INF, lam) for lam in LAM)]
    marks = {}
    for t in range(1, 25):
        k, dirs = mark(t)
        require(k in range(1, 625) and k not in marks, "marked block")
        match(words[26], dirs)
        marks[k] = t
        rows.append(tuple((s, point(k, s)) for s in dirs))
    require(sorted(map(Q, range(25))) == list(range(25)), "Q permutation")
    for i, j in CROSSES:
        before = Counter((w[i], w[j]) for w in rows)
        after = Counter((w[i], rows[Q(t)][j]) for t, w in enumerate(rows))
        require(before == after and len(before) == 25, ("cut projection", i, j))
    seq = [marks[k] for k in order if k in marks]
    S = [0]*25
    for t, u in zip(seq, seq[1:]+seq[:1]):
        S[t] = u
    tour = cycle([S[Q(t)] for t in range(25)], 25)
    text = (HERE.parent / "three-distances-explicit.md").read_text()
    for line in (seq, tour):
        require("\n"+" ".join(map(str, line))+"\n" in text, "list printed in the proof")


def check_letters(w, inner):
    n = 650
    require(len(w) == 625*650 + (600 if inner else 0), "length")
    for lag in (1, 2, 3):
        seen = bytearray(n*n)
        for i, x in enumerate(w):
            key = n*x + w[(i+lag) % len(w)]
            require(not seen[key], "repeated pair")
            seen[key] = 1
        for x in range(n):
            for y in range(n):
                want = x//25 != y//25 or (inner and x//25 == INF and x != y)
                require(seen[n*x+y] == want, ("wrong support", x, y, lag))


def attachment(words, order):
    """One attachment written out, with literal successor pointers."""
    marked = {mark(t)[0]: t for t in range(1, 25)}
    basic, _, _ = match(words[26], SAVED)
    w, cuts = [], {}
    for k in order:
        v = basic
        if k in marked:
            t = marked[k]
            v, j, _ = match(words[26], mark(t)[1])
            cuts[t] = len(w)+j   # after rotating to start at the fast cut
        w.extend(25*s+point(k, s) for s in v[3:]+v[:3])
    check_letters(w, False)
    extra = words[25]
    rename = dict(zip(extra[:6], LAM))
    rename.update(zip(sorted(set(extra)-set(rename)), sorted(set(extra)-set(LAM))))
    size = len(w)
    letters = w + [25*INF + rename[x] for x in extra]
    cuts[0] = size+3
    successor = list(range(1, len(letters)+1))
    successor[size-1], successor[-1] = 0, size
    for t in range(25):
        successor[cuts[t]-1] = cuts[Q(t)]
    out, i = [], 0
    while True:
        out.append(letters[i])
        i = successor[i]
        if not i:
            break
        require(len(out) < len(letters), "failed return")
    check_letters(out, True)
    return len(out)


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("bad data accepted")


def main():
    words = row_words()
    print("Orders 17 to 33: every pair once at distances 1, 2, 3, and the three window facts.")
    print("Strong circle of order 27: all 729 pairs at each distance,",
          strong_windows(), "disjoint distinct windows.")
    P, order = join_data()
    print("Field of order 25: one cycle of length 625, six projections bijective.")
    check_switch(words, order)
    print("Attachment: 24 window matches, six pair lists, and one cycle on the 25 cuts.")
    bad = list(words[17])
    bad[0], bad[1] = bad[1], bad[0]
    reject(check_word, bad, 17)
    reject(check_join, [P[1], P[0], *P[2:]])
    swap = lambda i: 1-i if i < 2 else i   # keeps one cycle, damages the projections
    reject(check_join, [swap(P[swap(i)]) for i in range(625)])
    reject(check_switch, words, list(reversed(order)))
    print("Four damaged inputs were rejected.")
    print("Complete attachment on 650 letters: one circle of length",
          attachment(words, order), "with the right pairs at all three distances.")


if __name__ == "__main__":
    main()
