"""Exact tests for the page on rows in Konane. Standard library only.

    python3 check.py          triples with at most 18 stones, and two larger rows
    python3 check.py 20       triples with at most 20 stones (more memory and time)

A position is the set of occupied squares. White stones stand on even squares, black ones on odd squares.
Black is Left (a positive value is good for Black). Values are canonical forms of combinatorial game theory.
Every failed test stops the program with a non-zero exit code (no 'assert' is used).
"""
import sys

sys.setrecursionlimit(100000)
FORMS, INDEX = [], {}                             # canonical forms: pairs of sets of numbers of forms
LE, CANON, SUM, VALUE = {}, {}, {}, {}


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def form(left, right):
    key = (frozenset(left), frozenset(right))
    if key not in INDEX:
        INDEX[key] = len(FORMS)
        FORMS.append(key)
    return INDEX[key]


def le(g, h):                                     # g <= h
    if g == h:
        return True
    if (g, h) not in LE:
        LE[g, h] = not any(le(h, x) for x in FORMS[g][0]) and not any(le(y, g) for y in FORMS[h][1])
    return LE[g, h]


def canonical(left, right):
    """Remove reversible and dominated options."""
    left, right = set(left), set(right)
    key = (frozenset(left), frozenset(right))
    if key in CANON:
        return CANON[key]
    changed = True
    while changed:
        changed, g = False, form(left, right)
        for x in left:
            back = next((y for y in FORMS[x][1] if le(y, g)), None)
            if back is not None:
                left, changed = (left - {x}) | FORMS[back][0], True
                break
        if changed:
            continue
        for x in right:
            back = next((y for y in FORMS[x][0] if le(g, y)), None)
            if back is not None:
                right, changed = (right - {x}) | FORMS[back][1], True
                break
    left = {x for x in left if not any(y != x and le(x, y) for y in left)}
    right = {x for x in right if not any(y != x and le(y, x) for y in right)}
    CANON[key] = form(left, right)
    return CANON[key]


def add(g, h):
    if g > h:
        g, h = h, g
    if (g, h) not in SUM:
        SUM[g, h] = canonical([add(x, h) for x in FORMS[g][0]] + [add(g, x) for x in FORMS[h][0]],
                              [add(x, h) for x in FORMS[g][1]] + [add(g, x) for x in FORMS[h][1]])
    return SUM[g, h]


ZERO = form((), ())
STAR = canonical([ZERO], [ZERO])
STAR2 = canonical([ZERO, STAR], [ZERO, STAR])
UP = canonical([ZERO], [STAR])
UPSTAR = add(UP, STAR)


def times(n, g):
    r = ZERO
    for _ in range(n):
        r = add(r, g)
    return r


def moves(board, black):
    """(from, to, new board): jumps over neighbours of the other colour, one or more in one direction."""
    for p in board:
        if p % 2 == black:
            for d in (2, -2):
                now, q = set(board), p
                while q + d // 2 in now and q + d not in now:
                    now -= {q, q + d // 2}
                    q += d
                    now.add(q)
                    yield p, q, frozenset(now)


def value(board):
    if not board:
        return ZERO
    shift = min(board) - min(board) % 2
    board = frozenset(p - shift for p in board)
    if board not in VALUE:
        VALUE[board] = canonical({value(b) for _, _, b in moves(board, 1)}, {value(b) for _, _, b in moves(board, 0)})
    return VALUE[board]


def row(k, m, n, gap):                            # S(k, m, n) for gap = 1, S(k, m., n) for gap = 2
    start = k + 1 + m + gap
    return frozenset([*range(k), *range(k + 1, k + 1 + m), *range(start, start + n)])


def name(g):
    for n in range(12):
        for s, t in ((ZERO, ""), (STAR, "*")):
            if g == add(times(n, UP), s):
                return ("0" if not n and not t else f"{n}up" * (n > 0)) + t
    return "*2" if g == STAR2 else "?"


def example():
    b = row(1, 2, 2, 2)
    need(b == {0, 2, 3, 6, 7}, "example")
    for black, who in ((1, "Black"), (0, "White")):
        for p, q, new in sorted(moves(b, black), key=lambda x: x[:2]):
            print(f"  {who} {p} -> {q} leaves {sorted(new)}, value {name(value(new))}")
    need({(p, q): name(value(new)) for black in (0, 1) for p, q, new in moves(b, black)}
         == {(3, 1): "0", (3, -1): "*", (7, 5): "*2", (2, 4): "1up*", (6, 8): "1up*"}, "options of the example")
    s = add(value(row(1, 2, 0, 2)), value(row(2, 0, 0, 2)))
    need(name(value(b)) == "2up" and name(s) == "1up" and le(s, value(b)) and s != value(b), "value of the example")
    print("S(1,2.,2) = 2up, but S(1,2) + S(2) = 1up")


def triples(limit):
    count, family, listed, other = 0, 0, [], []
    for total in range(1, limit + 1):
        for k in range(total + 1):
            for m in range(total - k + 1):
                n = total - k - m
                count += 1
                start = k + m + 3
                game = value(row(k, m, n, 2))
                parts = add(value(row(k, m, 0, 2)), value(frozenset(range(start, start + n))))
                if game == parts:
                    need(not (k == 1 and m and n and m % 2 == n % 2 == 0), "family (1, even, even)")
                elif k == 1 and m % 2 == n % 2 == 0:
                    family += 1
                    need(game == times((m + n) // 2, UPSTAR), "value in the family")
                elif k == m and k % 4 == 2 and n % 2 == 0:
                    listed.append((k, m, n))
                else:
                    other.append((k, m, n))
                need(game == parts or total >= 6 or (k, m, n) == (1, 2, 2), "smallest example")
    print(f"all {count} triples (k, m, n) with at most {limit} stones: S(k, m., n) is not S(k, m) + S(n) for")
    print(f"  {family} triples (1, 2j, 2k), always with the value (j+k)(up + *)")
    print("  the exceptions named in the source:", *listed)
    print("  others:", *other)
    need(set(other) <= {(3, 4, c) for c in range(6, 99, 2)}, "other exceptions")


# the positions of the proof, in cells {2i, 2i+1}: 'P' pair, 'W' white stone, 'B' black stone, '.' empty
def cells(text):
    return frozenset(2 * i + j for i, c in enumerate(text) for j in (0, 1) if c in ("PW", "PB")[j])


def text_r(a, m, k):
    return "P" * a + "." * (a > 0) + "W" * m + "P" * k


def text_t(a, m, k):
    return "W" + "." * (a == 0) + text_r(a, m, k)


def proof():
    r = q = t = same = 0
    for a in range(7):
        for m in range(4):
            for k in range(7 - a):
                n = a + k
                need(le(ZERO, add(value(cells(text_r(a, m, k))), STAR if n % 2 else ZERO)), f"Lemma 2 {a, m, k}")
                r += 1
                if n % 2:
                    for g in (1, 2, 3):
                        need(le(ZERO, value(cells("P" + "." * g + text_r(a, m, k)))), f"Lemma 3 {a, m, k, g}")
                        q += 1
                if n and (a or m):
                    v = value(cells(text_t(a, m, k)))
                    need(le(times(n, UPSTAR), v), f"Lemma 4 {a, m, k}")
                    t += 1
                    same += v == times(n, UPSTAR)
    need(all(cells(text_t(j, 0, k)) == row(1, 2 * j, 2 * k, 2) for j in range(1, 6) for k in range(1, 6)), "cells")
    print(f"positions of the proof: Lemma 2 in {r} cases, Lemma 3 in {q}, Lemma 4 in {t} (equality in {same})")
    seen, todo = set(), [cells(text_t(a, m, k)) for a in range(5) for m in range(3) for k in range(5 - a) if a or m]
    while todo:
        b = todo.pop()
        if b not in seen:
            seen.add(b)
            for black in (0, 1):
                for p, to, new in moves(b, black):
                    need((to < p) == bool(black), "Lemma 1")
                    todo.append(new)
    print(f"Lemma 1: in {len(seen)} positions White jumps only to the right and Black only to the left")
    for n in range(2, 13):
        need(times(n, UPSTAR) == canonical([ZERO], [times(n - 1, UPSTAR)]), "n(up + *)")
    need(times(1, UPSTAR) == canonical([ZERO, STAR], [ZERO]), "up + *")
    need(not le(UPSTAR, ZERO) and not le(ZERO, UPSTAR), "up + * and 0")
    need(all(value(row(1, 2 * j, 0, 2)) == times(j, UPSTAR) for j in range(1, 9)), "Scott")
    need(all(value(row(2 * k, 0, 0, 2)) == (STAR if k % 2 else ZERO) for k in range(1, 9)), "Ernst")
    print("known values used: n(up + *) for n <= 12, S(1,2j) and S(2k) for j, k <= 8")


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 18
    example()
    proof()
    triples(limit)
    if limit >= 18:
        v = {x: value(row(*x, 1)) for x in ((8, 6, 14), (4, 2, 10), (2, 2, 8))}
        need(v[8, 6, 14] == v[4, 2, 10] != v[2, 2, 8], "even-even-even")
        print("S(8,6,14) = S(4,2,10), and S(2,2,8) has another value")
    print("ALL TESTS PASS")


if __name__ == "__main__":
    main()
