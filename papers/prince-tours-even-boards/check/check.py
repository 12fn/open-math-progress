"""Checks tours that are read from standard input, one per line: side, k, x, y, x, y, ...
Then tests the single steps of the proof. Shares no code with tour.py. Whole numbers only, no packages.
Every test is repeated with planted errors, which it has to notice.   usage: check.py LARGEST_SIDE < tours"""
import os
import re
import sys
from math import gcd

largest = int(sys.argv[1])


def need(ok, what):
    if not ok:
        print("TEST FAILED:", what)
        sys.exit(1)


def dist(p, q):
    return abs(p[0] - q[0]) + abs(p[1] - q[1])


# ---------------------------------------------------------------- 1. the tours
def fault(side, k, t):
    """The first thing that is wrong with the tour t, or None."""
    if len(t) != side * side:
        return "number of cells"
    seen = [[False] * side for _ in range(side)]
    for x, y in t:
        if not (0 <= x < side and 0 <= y < side):
            return "cell outside the board"
        if seen[x][y]:
            return "cell visited twice"
        seen[x][y] = True
    for i in range(len(t)):
        if dist(t[i - 1], t[i]) != k:           # i = 0 is the closing step
            return "wrong step"
    return None


def frame(m):
    """The boundary of {0..m} x {0..m}, anticlockwise from (0, 0)."""
    p, d, out = (0, 0), [(1, 0), (0, 1), (-1, 0), (0, -1)], []
    for dx, dy in d:
        for _ in range(m):
            out.append(p)
            p = (p[0] + dx, p[1] + dy)
    return out


def properties(m, k, t):
    """(i) and (ii) in Proposition 8, for the tour or its half turn: the only frame steps that are not used are corner steps
    at the lower left and, if k divides m, {(0,0), (k,0)}. Returns the number of frame steps not used, or None."""
    ring, where = frame(m), {c: i for i, c in enumerate(t)}
    lost = []
    for p in range(4 * m):
        a, b = ring[p], ring[(p + k) % (4 * m)]
        if (where[a] - where[b]) % len(t) not in (1, len(t) - 1):
            lost.append((a, b))
    for turned in (False, True):
        e = [tuple((m - x, m - y) for x, y in pair) for pair in lost] if turned else lost
        corner = [pair for pair in e if pair[0][0] == 0 and pair[1][1] == 0 and pair[0][1] > 0 and pair[1][0] > 0]
        rest = [pair for pair in e if pair not in corner]
        if rest == [] or (m % k == 0 and rest == [((0, 0), (k, 0))]):
            return len(lost)
    return None


cases, cells, star, samples = [], 0, 0, []
for line in sys.stdin:
    v = [int(z) for z in line.split()]
    side, k, t = v[0], v[1], list(zip(v[2::2], v[3::2]))
    need(len(v) % 2 == 0, "half a cell in the input")
    f = fault(side, k, t)
    need(f is None, f"side {side}, k = {k}: {f}")
    cases.append((side, k))
    cells += len(t)
    if 3 <= k <= side - 3:
        need(properties(side - 1, k, t) == gcd(k, side - 1), f"Proposition 8 (i), (ii), side {side}, k = {k}")
        mirrored = [(side - 1 - x, y) for x, y in t]        # planted error: the wrong corner
        need(properties(side - 1, k, mirrored) is None, "planted error not noticed in Proposition 8")
        star += 1
    if side in (4, 10, 16):
        samples.append((side, k, t))
wanted = [(s, k) for s in range(2, largest + 1, 2) for k in range(1, s, 2)]
need(cases == wanted, f"{len(cases)} tours read, {len(wanted)} wanted")
print(f"tours: all {len(cases)} cases with even side 2..{largest} and odd k < side are good, {cells} cells in all")
print(f"Proposition 8 (i), (ii): right in all {star} cases with 3 <= k <= side - 3; exactly gcd(k, side - 1) frame steps are not used")
planted = 0
for side, k, t in samples:
    a, b = 1, len(t) // 2
    swapped = t[:]
    swapped[a], swapped[b] = t[b], t[a]
    for bad, kk in ((swapped, k), (t[:-1], k), (t[:-1] + t[:1], k), (t[:-1] + [(side, 0)], k), (t, k + 2),
                    (t[:b] + t[b:][::-1], k)):
        if bad is swapped and all(dist(bad[i - 1], bad[i]) == k for i in range(len(t))):
            continue                            # an exchange can by chance give another tour
        need(fault(side, kk, bad) is not None, f"planted error not noticed, side {side}, k = {k}")
        planted += 1
print(f"planted errors in tours: {planted}, all noticed")


# ---------------------------------------------------------------- 2. the tight board (Section 2)
def turn(k, c, j):
    x, y = c
    return [(x, y), (k - y, x), (k - x, k - y), (y, k - x)][j % 4]


def tight(n, plant=0):
    """Lemmas 2 and 3, Propositions 4 and 5 for the board of side 2n. Returns True or the name of the step that fails.
    plant = 1, ..., 6 plants an error."""
    k = 2 * n - 1

    def a(j, c, i):
        return turn(k, (i, c - i), j)

    def b(j, c, i):
        return turn(k, (n + i, n + c - 1 - i - 2 * (plant == 1)), j)

    def level(c):
        return [a(j, c, i) for j in range(4) for i in range(c + 1)] + [b(j, c, i) for j in range(4) for i in range(c)]

    board = [cell for c in range(n) for cell in level(c)]
    if len(board) != 4 * n * n or set(board) != {(x, y) for x in range(2 * n) for y in range(2 * n)}:
        return "Lemma 2"
    for c in range(n):
        for j in range(4):
            if any(dist(a(j, c, i), b(j, c, i)) != k or dist(b(j, c, i), a(j + (plant == 2), c, i + 1)) != k for i in range(c)):
                return "Lemma 3 (1)"
            if dist(a(j, c, 0), a(j + 1 + (plant == 3), c, 0)) != k or dist(a(j, c, c), a(j + 1, c, c)) != k:
                return "Lemma 3 (2)"
            if c and dist(a(j - 1 + (plant == 4), c - 1, 0), b(j, c, c - 1)) != k:
                return "Lemma 3 (3)"
    for c in range(1, n):                       # S1 and S2 contain each cell of the level exactly once
        zig = [[z for i in range(c) for z in (a(j, c, i), b(j, c, i))] + [a(j, c, c)] for j in range(4)]
        s1 = zig[0] + [a(1, c, c), a(2, c, c)] + zig[3][::-1] + zig[2][:len(zig[2]) - (plant != 5)]
        s2 = zig[1][-2::-1] if plant != 6 else zig[1][:-1]
        if sorted(s1 + s2) != sorted(level(c)) or len(set(s1 + s2)) != 8 * c + 4:
            return "Proposition 4, cells"
        if any(dist(s[i], s[i + 1]) != k for s in (s1, s2) for i in range(len(s) - 1)):
            return "Proposition 4, steps"
        ends = (s1[0], s1[-1], s2[0], s2[-1])
        if ends != (a(0, c, 0), b(2, c, c - 1), b(1, c, c - 1), a(1, c, 0)):
            return "Proposition 4, ends"
        if dist(s1[-1], a(1, c - 1, 0)) != k or dist(s2[0], a(0, c - 1, 0)) != k:
            return "Proposition 4, links"
    if (a(0, n - 1, 0), a(1, n - 1, 0)) != ((0, n - 1), (n, 0)):
        return "Proposition 5"
    far = [dist((n - 1, n - 1), cell) for cell in board]
    return True if max(far) == 2 * n else "range of k"


for n in range(2, 31):
    r = tight(n)
    need(r is True, f"{r}, n = {n}")
    for plant, name in enumerate(("Lemma 2", "Lemma 3 (1)", "Lemma 3 (2)", "Lemma 3 (3)", "Proposition 4, cells", "Proposition 4, ends"), 1):
        need(tight(n, plant) == name, f"planted error {plant} not noticed in the tight board, n = {n}")
print("tight board: Lemmas 2 and 3 and the paths S1, S2 are right for n = 2..30; planted errors noticed")


# ---------------------------------------------------------------- 3. the frames (Section 3)
def frame_steps(m, k):
    """Lemma 6: every step has length k. Returns the number of cycles, or None if a step is wrong."""
    ring = frame(m)
    size = 4 * m
    if len(set(ring)) != size or any(dist(ring[p], ring[(p + k) % size]) != k for p in range(size)):
        return None
    left, cycles = set(range(size)), 0
    while left:
        start = p = min(left)
        cycles += 1
        while p in left:
            left.remove(p)
            if (p - start) % gcd(k, m):
                return None
            p = (p + k) % size
    return cycles


def switch_ok(m, k, u, v, uu, vv):
    """uv is a frame edge of the outer board, uu vv one of the inner board, and the two new steps have length k."""
    outer = {c: p for p, c in enumerate(frame(m))}
    inner = {(x + 1, y + 1): p for p, (x, y) in enumerate(frame(m - 2))}
    return (u in outer and v in outer and uu in inner and vv in inner
            and (outer[u] - outer[v]) % (4 * m) in (k, 4 * m - k)
            and (inner[uu] - inner[vv]) % (4 * m - 8) in (k, 4 * m - 8 - k)
            and dist(u, uu) == k and dist(v, vv) == k)


frames = switches = 0
for k in range(3, 26, 2):
    for m in range(k, 4 * k + 5, 2):
        g = gcd(k, m)
        need(frame_steps(m, k) == g, f"Lemma 6, k = {k}, m = {m}")
        need(frame_steps(m, m + 2) is None, "planted error not noticed in a frame")
        frames += 1
        if m == k:
            continue
        for i in range(1, k):
            u, v, uu, vv = (i, 0), (0, k - i), (1, k - i + 1), (i + 1, 1)
            need(switch_ok(m, k, u, v, uu, vv), f"switch Q_{i}, k = {k}, m = {m}")
            need(not switch_ok(m, k, u, v, vv, uu), "planted error not noticed in a switch")
            switches += 1
        if g == k:
            u, v, uu, vv = (0, 0), (k, 0), (k - 1, 1), (2 * k - 1, 1)
            need(m >= 3 * k and (m - 2) % k != 0 and switch_ok(m, k, u, v, uu, vv), f"switch R, k = {k}, m = {m}")
            need(not switch_ok(m, k, u, v, vv, uu), "planted error not noticed in switch R")
            switches += 1
print(f"frames: {frames} frames with 3 <= k <= 25 and k <= m <= 4k + 4, {switches} switches are right; planted errors noticed")


# ---------------------------------------------------------------- 4. the tables printed in README.md and paper.tex
def table_tour(rows):
    side = len(rows)
    cell = {rows[side - 1 - y][x]: (x, y) for y in range(side) for x in range(side)}
    return [cell.get(i, (-1, -1)) for i in range(1, side * side + 1)]


root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
readme = open(os.path.join(root, "README.md"), encoding="utf-8").read()
rows = [[int(z) for z in re.findall(r"\d+", r)] for r in re.findall(r"^\|(?: *\d+ *\|){4}$", readme, re.M)]
need(len(rows) == 4 and fault(4, 3, table_tour(rows)) is None, "the 4 x 4 table in README.md")
rows[0][0], rows[0][1] = rows[0][1], rows[0][0]
need(fault(4, 3, table_tour(rows)) is not None, "planted error not noticed in the 4 x 4 table")
tex = open(os.path.join(root, "paper", "paper.tex"), encoding="utf-8").read()
part = re.search(r"% table 4 x 4\n(.*?)% end of table", tex, re.S)
need(part is not None, "the 4 x 4 table in paper.tex is missing")
rows = [[int(z) for z in r.split("&")] for r in part.group(1).replace(r"\\", "\n").split("\n") if "&" in r]
need(len(rows) == 4 and fault(4, 3, table_tour(rows)) is None, "the 4 x 4 table in paper.tex")
print("tables: the 4 x 4 boards in README.md and paper.tex are good; planted error noticed")
print("ALL TESTS PASS")
