"""Checks for the page "The domination number of benzenoids". Standard library only, whole numbers only.

Hexagons have the centres (q, r); neighbours differ by (1,0), (0,1), (-1,1) or their negatives.
Corner (q, r, 0) lies in the hexagons (q,r), (q+1,r), (q,r+1).
Corner (q, r, 1) lies in the hexagons (q+1,r), (q,r+1), (q+1,r+1).
"""
import random
import sys

STEPS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def need(ok, message):
    if not ok:
        print("CHECK FAILED:", message)
        sys.exit(1)


# ---------- the lattice ----------
def corners(h):
    q, r = h                                    # in cyclic order
    return [(q, r, 0), (q - 1, r, 1), (q - 1, r, 0), (q - 1, r - 1, 1), (q, r - 1, 0), (q, r - 1, 1)]


def lattice_neighbours(v):
    q, r, t = v
    return [(q, r, 1), (q - 1, r, 1), (q, r - 1, 1)] if t == 0 else [(q, r, 0), (q + 1, r, 0), (q, r + 1, 0)]


def turn(v):
    """Turn the corner v by 120 degrees around the centre of the hexagon (0,0): (q,r) -> (-q-r, q)."""
    q, r, t = v
    three = [(q, r), (q + 1, r), (q, r + 1)] if t == 0 else [(q + 1, r), (q, r + 1), (q + 1, r + 1)]
    three = {(-a - b, a) for a, b in three}
    a, b = min(x for x, _ in three), min(y for _, y in three)
    return (a, b, 0) if (a, b) in three else (a, b, 1)


def label(v):
    q, r, t = v
    return (q + 2 * r + 3 * t) % 4


LABELLINGS = [label, lambda v: label(turn(v)), lambda v: label(turn(turn(v)))]


# ---------- the graph of a set of hexagons ----------
def graph(hexagons):
    hexagons = set(hexagons)
    count = {}
    for h in hexagons:
        c = corners(h)
        for i in range(6):
            e = frozenset((c[i], c[(i + 1) % 6]))
            count[e] = count.get(e, 0) + 1
    nb = {}
    for e in count:
        a, b = e
        nb.setdefault(a, set()).add(b)
        nb.setdefault(b, set()).add(a)
    g = {"h": len(hexagons), "n": len(nb), "m": len(count), "nb": nb}
    g["n2"] = sum(len(s) == 2 for s in nb.values())
    kinds = [(sum(len(nb[v]) for v in e), c) for e, c in count.items()]
    g["n22"] = sum(k == 4 for k, _ in kinds)
    g["n23"] = sum(k == 5 for k, _ in kinds)
    g["e"] = sum(k == 6 and c == 1 for k, c in kinds)       # exterior edges with both ends of degree 3
    g["i"] = sum(k == 6 and c == 2 for k, c in kinds)       # interior edges, both ends have degree 3
    need(set(map(len, nb.values())) <= {2, 3}, "a degree is not 2 or 3")
    need(3 * g["n"] - g["n2"] == 2 * g["m"], "handshake")
    need(g["n22"] - g["e"] == 6 * (g["n"] - g["m"] + g["h"]), "identity for n22 - e")
    return g


def connected(cells, step):
    cells = set(cells)
    seen, todo = set(), [min(cells)]
    while todo:
        x = todo.pop()
        if x in cells and x not in seen:
            seen.add(x)
            todo += step(x)
    return len(seen) == len(cells)


def is_benzenoid(hexagons):
    """Connected and without holes."""
    near = lambda h: [(h[0] + a, h[1] + b) for a, b in STEPS]
    qs, rs = [h[0] for h in hexagons], [h[1] for h in hexagons]
    outside = [(q, r) for q in range(min(qs) - 1, max(qs) + 2) for r in range(min(rs) - 1, max(rs) + 2)
               if (q, r) not in hexagons]
    return connected(hexagons, near) and connected(outside, near)


def bounds6(g):
    """Six times the bounds: ours, m/2 - h, and numbers 1 to 5 of the list for all benzenoids."""
    ours = 3 * g["m"] - 6 * g["h"] - g["e"]
    return ours, 3 * g["m"] - 6 * g["h"], [
        6 * (g["h"] + g["e"] + 1), 3 * g["n22"] + 6 * g["i"] - 6, 3 * g["m"] - 6 * g["e"],
        3 * g["n2"] + 12 * g["n23"], 6 * max(g["h"], g["n23"]) + 6]


# ---------- the exact domination number: sweep over the corners, keep the best cost of each state ----------
def gamma(g, direction=None):
    nb = g["nb"]
    best = None
    for f in ([direction] if direction else [(3, 0), (0, 3), (3, 3), (3, -3), (6, 3), (3, 6)]):
        pos = lambda v: (f[0] * (3 * v[0] + 1 + v[2]) + f[1] * (3 * v[1] + 1 + v[2]), v)
        order = sorted(nb, key=pos)
        place = {v: i for i, v in enumerate(order)}
        last = {v: max([place[v]] + [place[u] for u in nb[v]]) for v in order}
        width = max(sum(1 for v in order[:i + 1] if last[v] > i) for i in range(len(order)))
        if best is None or width < best[0]:
            best = width, order, place, last
    _, order, place, last = best
    # a state is a pair of sets of open corners: chosen ones, and ones that still need a chosen neighbour
    states = {(frozenset(), frozenset()): 0}
    for i, v in enumerate(order):
        earlier = {u for u in nb[v] if place[u] < i}
        closing = {u for u in earlier | {v} if last[u] == i}
        new = {}
        for (chosen, waiting), cost in states.items():
            for take in (0, 1):
                if take:
                    c, w = chosen | {v}, waiting - earlier
                else:
                    c, w = chosen, waiting if chosen & earlier else waiting | {v}
                if w & closing:
                    continue
                s = (c - closing, w)
                if new.get(s, 10**9) > cost + take:
                    new[s] = cost + take
        states = new
    need(list(states) == [(frozenset(), frozenset())], "the sweep did not end in the empty state")
    return states[(frozenset(), frozenset())]


def dominates(chosen, g):
    chosen = set(chosen)
    return chosen <= set(g["nb"]) and all(v in chosen or chosen & s for v, s in g["nb"].items())


# ---------- the construction of the proof ----------
def twelve_sets(g):
    nb = g["nb"]
    for lab in LABELLINGS:
        value = {v: lab(v) for v in nb}
        for j in range(4):
            chosen = {v for v in nb if value[v] == j}
            left = {v for v in nb if v not in chosen and not nb[v] & chosen}
            need(all(len(nb[v]) == 2 for v in left), "an uncovered corner has degree 3")
            result, seen = set(chosen), set()
            for v in sorted(left):
                if v in seen:
                    continue
                part, todo = set(), [v]
                while todo:
                    x = todo.pop()
                    if x not in part:
                        part.add(x)
                        todo += nb[x] & left
                seen |= part
                middle = [x for x in sorted(part) if part <= nb[x] | {x}]
                need(len(part) <= 3 and middle, "a path of uncovered corners is too long")
                result.add(middle[0])
            need(dominates(result, g), "a constructed set does not dominate")
            yield result


def test_construction(g):
    sizes = [len(s) for s in twelve_sets(g)]
    ours = bounds6(g)[0]
    need(len(sizes) == 12 and sum(sizes) == 2 * ours, "the twelve sizes do not have the predicted sum")
    need(6 * min(sizes) <= ours, "the best of the twelve sets is too large")
    return min(sizes)


# ---------- all benzenoids ----------
def canonical(hexagons):
    forms = []
    for flip in (0, 1):
        s = [(r, q) if flip else (q, r) for q, r in hexagons]
        for _ in range(6):
            s = [(-r, q + r) for q, r in s]
            a, b = min(x for x, _ in s), min(y for _, y in s)
            forms.append(tuple(sorted((x - a, y - b) for x, y in s)))
    return min(forms)


def grow(level):
    """Every benzenoid with h + 1 hexagons arises from one with h hexagons (Lemma 3.1 of the source)."""
    return sorted({canonical(s + (x,)) for s in level for h in s for a, b in STEPS
                   for x in [(h[0] + a, h[1] + b)] if x not in s and is_benzenoid(set(s) | {x})})


# ---------- the examples ----------
def comb(s):
    """A zigzag spine of s + 2 hexagons, and one more hexagon on the free side of each of the s inner ones."""
    p, cells = (0, 0), [(0, 0)]
    for i in range(s + 1):
        a, b = STEPS[i % 2]
        p = (p[0] + a, p[1] + b)
        cells.append(p)
        if i < s:
            a, b = STEPS[5] if i % 2 == 0 else STEPS[2]
            cells.append((p[0] + a, p[1] + b))
    need(len(set(cells)) == 2 * s + 2, "the hexagons of the comb are not different")
    return cells


def ring(k):
    return [(q, r) for q in range(-k, k + 1) for r in range(-k, k + 1) if max(abs(q), abs(r), abs(q + r)) < k]


SHAPE323 = [(q, r) for q in range(-12, 12) for r in range(-11, 13)
            if -12 <= q + r <= 12 and -18 <= q - r <= 15 and abs(2 * q + r) <= 18 and abs(q + 2 * r) <= 18]
TEN = [(0, 1), (0, 4), (1, 1), (1, 2), (1, 3), (2, 0), (2, 3), (3, 3), (3, 4), (4, 2)]


def main():
    print("1. The labels")
    window = [(q, r) for q in range(12) for r in range(12)]
    for k, lab in enumerate(LABELLINGS):
        unequal = set()
        for q, r in window:
            for v in ((q, r, 0), (q, r, 1)):
                need({lab(u) for u in [v] + lattice_neighbours(v)} == {0, 1, 2, 3}, "a corner and its neighbours do not have four labels")
            c = corners((q, r))
            need(all(c[(i + 1) % 6] in lattice_neighbours(c[i]) for i in range(6)), "the corners of a hexagon are not a cycle")
            unequal.add(tuple(i for i in range(3) if lab(c[i]) != lab(c[i + 3])))
        need(len(unequal) == 1 and len(min(unequal)) == 1, "the opposite corners do not have the predicted labels")
        print(f"   labelling {k + 1}: a corner and its three neighbours always have four different labels;"
              f" opposite corners: pair {min(unequal)[0] + 1} differs, the two others agree")

    print("2. All benzenoids with at most 7 hexagons: exact domination number")
    level, total = [((0, 0),)], 0
    expected = [1, 1, 3, 7, 22, 81, 331]
    for h in range(1, 8):
        if h > 1:
            level = grow(level)
        need(len(level) == expected[h - 1], "wrong number of benzenoids")
        equal = []
        for s in level:
            g = graph(s)
            need(g["n"] - g["m"] + g["h"] == 1 and g["n22"] - g["e"] == 6, "Euler's formula")
            d = gamma(g)
            ours, simple, listed = bounds6(g)
            need(6 * d <= ours <= simple, "the theorem fails")
            need(all(6 * d <= x for x in listed), "a bound of the list fails for h <= 7")
            need(d <= test_construction(g), "a constructed set is smaller than the minimum")
            if 6 * d == ours:
                equal.append((d, "also m/2 - h" if 6 * d == simple else "not m/2 - h"))
            total += 1
        print(f"   h = {h}: {len(level)} benzenoids, the theorem holds, equality:", equal if equal else "none")
    print(f"   {total} benzenoids, numbers 1 to 5 of the list hold for all of them")
    g = graph(TEN)
    need(is_benzenoid(set(TEN)) and 6 * gamma(g) == bounds6(g)[0], "the example with 10 hexagons")
    print(f"   an example with 10 hexagons: domination number {gamma(g)} = m/2 - h - e/6")

    print("3. The construction for random sets of hexagons, also with holes and in several parts")
    rng = random.Random(1223)
    kinds = [0, 0, 0]
    for trial in range(600):
        size = rng.randint(2, 60)
        if trial % 2:
            cells = {(rng.randint(0, 9), rng.randint(0, 9)) for _ in range(size)}
        else:
            cells = {(0, 0)}
            while len(cells) < size:
                q, r = rng.choice(sorted(cells))
                a, b = rng.choice(STEPS)
                cells.add((q + a, r + b))
        test_construction(graph(cells))
        near = lambda h: [(h[0] + a, h[1] + b) for a, b in STEPS]
        kinds[0 if is_benzenoid(cells) else 1 if connected(cells, near) else 2] += 1
    print(f"   {kinds[0]} benzenoids, {kinds[1]} connected sets with holes, {kinds[2]} sets in several parts:"
          " the sum of the twelve sizes is always 12(m/2 - h - e/6)")

    print("4. Numbers 3 and 5 of the list: the zigzag spine with s hexagons hung on")
    for s in range(1, 13):
        cells = comb(s)
        g = graph(cells)
        need(is_benzenoid(set(cells)), "the comb is not a benzenoid")
        need((g["h"], g["n"], g["m"], g["e"], g["n23"]) == (2 * s + 2, 8 * s + 10, 10 * s + 11, 3 * s, 2 * s + 4), "counts of the comb")
        d, low = gamma(g), -(-(9 * s + 12) // 4)
        _, _, listed = bounds6(g)
        need(low <= d, "the lower bound for the comb")
        need(6 * d <= bounds6(g)[0], "the theorem fails for a comb")
        words = [f"no. {i} false" for i in (3, 5) if 6 * d > listed[i - 1]]
        if s in (8, 10):
            need(len(words) == 2, "no. 3 or no. 5 is not false")
        if s == 10:
            need(d == low == 26, "the domination number for h = 22 is not 26")
        print(f"   h = {g['h']}: n = {g['n']}, m = {g['m']}, e = {g['e']}, n23 = {g['n23']}, domination number {d}"
              f" (by hand at least {low}), no. 3 says {listed[2] / 6}, no. 5 says {listed[4] // 6}", *words)

    print("5. Number 4 of the list")
    for name, cells in (("the example", SHAPE323), ("17 rings around a hexagon", ring(18)), ("16 rings around a hexagon", ring(17))):
        g = graph(cells)
        need(is_benzenoid(set(cells)), "the example is not a benzenoid")
        low, bound = -(-g["n"] // 4), bounds6(g)[2][3]
        verdict = "false" if 6 * low > bound else "not decided by n/4"
        need((verdict == "false") == (name != "16 rings around a hexagon"), "number 4")
        if name != "the example":
            k = 18 if g["h"] == 919 else 17
            need((g["h"], g["n"], g["n2"], g["n23"]) == (3 * k * k - 3 * k + 1, 6 * k * k, 6 * k, 12 * (k - 1)), "counts of the rings")
        print(f"   {name}: h = {g['h']}, n = {g['n']}, n2 = {g['n2']}, n23 = {g['n23']}, no. 4 says {bound / 6},"
              f" but at least n/4, so {low}, are needed: {verdict}")
    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()
