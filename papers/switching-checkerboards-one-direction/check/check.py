"""Tests the steps of the paper. The sequences of switches come from switches.py; they are checked here with separate code.
Whole numbers only, no packages. Every test is repeated with planted errors, which it has to notice."""
import itertools
import os
import random
import re
import sys

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
sys.path.insert(0, root)
import switches
from switches import Failed, path


def need(ok, what):
    if not ok:
        print("TEST FAILED:", what)
        sys.exit(1)


# ---------------------------------------------------------------- separate code: switches, partial sums, pits
def switched(A, i, j, k, m):
    """The grid after the switch, or None if there is no 01/10 at this place."""
    if not (0 <= i < j < len(A) and 0 <= k < m < len(A[0])) or (A[i][k], A[i][m], A[j][k], A[j][m]) != (0, 1, 1, 0):
        return None
    B = [list(row) for row in A]
    B[i][k] = B[j][m] = 1
    B[i][m] = B[j][k] = 0
    return tuple(map(tuple, B))


def leads(A, B, steps):
    for s in steps:
        A = A and switched(A, *s)
    return A == B


def heights(A, B):
    """T_ik = (ones among the first i rows and k columns of B) - (the same for A)."""
    p, q = len(A), len(A[0])
    return [[sum(B[r][c] - A[r][c] for r in range(i + 1) for c in range(k + 1)) for k in range(q - 1)] for i in range(p - 1)]


def matrix(T):
    """M from T by formula (1)."""
    p, q = len(T) + 1, len(T[0]) + 1

    def t(i, k):
        return T[i][k] if 0 <= i < p - 1 and 0 <= k < q - 1 else 0
    return [[t(r, c) + t(r - 1, c - 1) - t(r, c - 1) - t(r - 1, c) for c in range(q)] for r in range(p)]


def has_pit(T):
    """Water test: raise the level at each cell to the lowest height at which it can run off; a pit is where water stays."""
    p, q = len(T), len(T[0])
    top = max(map(max, T))
    water = [[top] * q for _ in range(p)]
    moved = True
    while moved:
        moved = False
        for i in range(p):
            for k in range(q):
                near = [water[a][b] if 0 <= a < p and 0 <= b < q else 0 for a, b in ((i - 1, k), (i + 1, k), (i, k - 1), (i, k + 1))]
                w = max(T[i][k], min(near))
                if w < water[i][k]:
                    water[i][k], moved = w, True
    return water != [list(row) for row in T]


def starts(M, rng=None):
    """All starts A with A and A + M binary, or one random start."""
    free = [(r, c) for r in range(len(M)) for c in range(len(M[0])) if M[r][c] == 0]
    for values in (itertools.product((0, 1), repeat=len(free)) if rng is None else [[rng.randrange(2) for _ in free]]):
        A = [[0 if m == 1 else 1 for m in row] for row in M]
        for (r, c), v in zip(free, values):
            A[r][c] = v
        yield tuple(map(tuple, A)), tuple(tuple(a + m for a, m in zip(x, y)) for x, y in zip(A, M))


def grid(s):
    return tuple(tuple(int(z) for z in row) for row in s.split("/"))


# ---------------------------------------------------------------- 1. the proof of Theorem 1 as a program
def random_landscape(rng, p, q, tries):
    """Adds and takes away random rectangles as long as M has entries -1, 0, 1 and there is no pit."""
    T = [[0] * (q - 1) for _ in range(p - 1)]
    for _ in range(tries):
        i, k = rng.randrange(p - 1), rng.randrange(q - 1)
        j, m, e = rng.randrange(i + 1, p), rng.randrange(k + 1, q), rng.choice((1, 1, 1, -1))
        U = [[t + e * (i <= a < j and k <= b < m) for b, t in enumerate(row)] for a, row in enumerate(T)]
        if min(map(min, U)) >= 0 and all(abs(x) <= 1 for row in matrix(U) for x in row) and not has_pit(U):
            T = U
    return T


rng = random.Random(5)
pairs = moves = steep = highest = 0
count = [0, 0]
samples = []
for p, q, number, tries in ((4, 4, 300, 20), (5, 6, 400, 40), (7, 7, 300, 80), (9, 12, 120, 160), (14, 14, 40, 400)):
    for _ in range(number):
        T = random_landscape(rng, p, q, tries)
        M = matrix(T)
        for _ in range(3):
            A, B = next(starts(M, rng))
            need(heights(A, B) == T, "partial sums")
            try:
                steps = path(A, B, count=count)
            except Failed as e:
                need(False, f"a claim of the proof: {e}")
            need(leads(A, B, steps), "a sequence of switches is wrong")
            pairs += 1
            moves += len(steps)
            if len(samples) < 600:
                samples.append((A, B, steps))
        highest = max(highest, max(map(max, T)))
        rim = [[0] * (q + 1)] + [[0] + row + [0] for row in T] + [[0] * (q + 1)]
        steep += any(abs(rim[a][b] - rim[a + c][b + d]) > 1 for a in range(p) for b in range(1, q) for c, d in ((0, 1), (1, 0), (1, 1), (1, -1)))
print(f"Theorem 1: {pairs} random pairs from 4 x 4 to 14 x 14, heights up to {highest}: {count[0]} discs, {count[1]} reconnections,")
print(f"   {moves} switches, every claim of the proof holds; condition (iii) fails for {steep} of the {pairs // 3} landscapes")

noticed = [0, 0, 0, 0]
for A, B, steps in samples:
    for plant in (1, 2, 3):
        try:
            noticed[plant - 1] += not leads(A, B, path(A, B, plant))
        except Failed:
            noticed[plant - 1] += 1
    if steps:
        i, j, k, m = steps[-1]
        for bad in (steps[:-1], steps + [steps[0]], steps[:-1] + [(i, j, m, k)], steps[:-1] + [(j, i, m, k)]):
            need(not leads(A, B, bad), "planted error not noticed in a sequence")
            noticed[3] += 1
need(all(noticed), "planted errors not noticed in the proof")
print(f"   planted errors: wrong turn, wrong loop, wrong order of the two parts, wrong sequence: noticed {noticed} times")

# ---------------------------------------------------------------- 2. the ring with a tab, and the ring (Section 4)
tab, ring = [[0, 1, 1, 1], [1, 1, 0, 1], [0, 1, 1, 1]], [[1, 1, 1], [1, 0, 1], [1, 1, 1]]
FIRST, TOP, MID, BOT = (1, 2, 0, 2), (0, 1, 1, 4), (1, 2, 3, 4), (2, 3, 1, 4)
ORDER = {(0, 0): (TOP, MID, BOT), (0, 1): (BOT, TOP, MID), (1, 0): (MID, TOP, BOT), (1, 1): (BOT, MID, TOP)}
need(has_pit(tab) and has_pit(ring), "the pits")
total = 0
for A, B in starts(matrix(tab)):
    need(leads(A, B, (FIRST,) + ORDER[A[1][4], A[2][4]]), "the four orders")
    C = switched(A, *FIRST)
    need(not has_pit(heights(C, B)) and leads(C, B, path(C, B)), "the ring is open after the first switch")
    others = [o for de, o in ORDER.items() if de != (A[1][4], A[2][4])]
    need(not any(leads(A, B, (FIRST,) + o) for o in others), "planted error not noticed: a wrong order")
    total += 1
need(total == 256, "number of starts")
print(f"Theorem 2: for all {total} starts the order of the proof works, and each of the three other orders fails")


def reaches(A, B):
    """Forward search. A height that has become negative cannot be repaired."""
    seen, todo = {A}, [A]
    while todo:
        C = todo.pop()
        if C == B:
            return True
        for i, j in itertools.combinations(range(len(A)), 2):
            for k, m in itertools.combinations(range(len(A[0])), 2):
                D = switched(C, i, j, k, m)
                if D and D not in seen and min(map(min, heights(D, B))) >= 0:
                    seen.add(D)
                    todo.append(D)
    return False


stuck = ["/".join("".join(map(str, row)) for row in A) for A, B in starts(matrix(ring)) if not reaches(A, B)]
need(stuck == ["0001/1101/1011/1000", "0111/0100/0010/1110"], f"the ring: {stuck}")
A, B = next(pair for pair in starts(matrix(ring)) if pair[0] == grid(stuck[0]))
for plant in (0, 4):
    try:
        path(A, B, plant)
        need(False, "planted pit not noticed")
    except Failed:
        pass
print(f"Corollary 4: for the ring exactly 2 of 256 starts fail: {stuck[0]} and {stuck[1]}")
target = B
need(switches.pits(switches.landscape(matrix([[1, 2, 2, 2, 1], [1, 2, 1, 2, 1], [1, 2, 2, 2, 1]])), 4, 6) == [(1, 2, 1)], "a pit at level 1")

# ---------------------------------------------------------------- 3. what is printed in paper.tex and README.md
tex = open(os.path.join(root, "paper", "paper.tex"), encoding="utf-8").read()


def printed(name):
    part = re.search(r"% matrix " + re.escape(name) + r"\n(.*?)% end", tex, re.S)
    need(part is not None, f"matrix {name} in paper.tex is missing")
    return [[z.strip() for z in row.split("&")] for row in part.group(1).replace(r"\\", "\n").split("\n") if "&" in row]


def symbols(M):
    return [[{1: "+", -1: "-", 0: "0"}[m] for m in row] for row in M]


need(printed("T") == [[str(t) for t in row] for row in tab], "T in the paper")
need(printed("M") == symbols(matrix(tab)), "M in the paper")
A, B = printed("A"), printed("B")
letters = sorted({z for row in A for z in row if z.isalpha()})
need(letters == list("abcdefgh"), "the free entries in the paper")
seen = set()
for values in itertools.product("01", repeat=8):
    put = dict(zip(letters, values))
    seen.add(tuple(tuple(tuple(int(put.get(z, z)) for z in row) for row in X) for X in (A, B)))
need(seen == set(starts(matrix(tab))), "A and A' in the paper")
A[0][0], A[0][1] = A[0][1], A[0][0]
need(tuple(tuple(int(put.get(z, z)) for z in row) for row in A) not in {a for a, _ in seen}, "planted error not noticed in the matrix A")


def forced(half, rows):
    """Follows one chain of forced entries in the proof of Corollary 4. Every step must be forced by the entries known so far."""
    known = {"b": half}
    part = tex.split(f"Let $b={half}$. Then ")[1].split("So $A=")[0]
    for i, j, k, m, letter, value in re.findall(r"\$(\d)(\d)\|(\d)(\d)\$ gives \$([a-i])=([01])\$", part):
        i, j, k, m = int(i) - 1, int(j) - 1, int(k) - 1, int(m) - 1
        cut = {(r, c) for r in range(i, j) for c in range(k, m)}
        four = [known.get(z, z) for z in (rows[i][k], rows[i][m], rows[j][k], rows[j][m])]
        open_entry = [n for n in range(4) if four[n] == letter]
        if (1, 1) in cut or not cut & {(0, 1), (1, 0), (1, 2), (2, 1)} or len(open_entry) != 1:
            return None
        four[open_entry[0]] = str(1 - int(value))       # with the other value the switch would be possible
        if four != ["0", "1", "1", "0"]:
            return None
        known[letter] = value
    return "/".join("".join(known.get(z, z) for z in row) for row in rows)


def in_paper(name, rows):
    return name + r"=\left(\begin{array}{@{\,}cccc@{\,}}" + r"\\".join("&".join(row) for row in rows) + r"\end{array}\right)" in tex


general = ["0bc1", "d10e", "f01g", "1hi0"]
need(in_paper(" A", general) and in_paper("A'", ["1bc0", "d01e", "f10g", "0hi1"]), "A and A' of Corollary 4 in the paper")
need(all(in_paper(name, start.split("/")) for name, start in zip(("A_0", "A_1"), stuck)), "A_0 and A_1 in the paper")
need([forced("0", general), forced("1", general)] == stuck, "the two chains in the proof of Corollary 4")
need(forced("1", ["0bc1", "d10e", "f01g", "1ih0"]) != stuck[1], "planted error not noticed in a chain")
rows = open(os.path.join(root, "check", "logs", "exhaustive.log"), encoding="utf-8").read()
lines = re.findall(r"^(\d) x (\d) table: (\d+) .*?, (\d+) pairs; \(ii\) holds for (\d+), .*? for (\d+) of them; .*? for (\d+), .*? for (\d+) of them$", rows, re.M)
need(len(lines) == 4, "check/logs/exhaustive.log")
for p, q, *numbers in lines:
    row = rf"${p}\times{q}$ & " + " & ".join(numbers) + r" \\"
    need(row in tex, f"the table in the paper: {row}")
print("paper: the matrices of Theorem 2 and Corollary 4, the two chains and the table of Section 5 agree with the programs")

readme = open(os.path.join(root, "README.md"), encoding="utf-8").read()
examples = 0
for block in re.findall(r"```text\n(.*?)```", readme, re.S):
    rows = [line.split("→") for line in block.strip().split("\n") if "→" in line]
    grids = [tuple(tuple(int(z) for z in part if z in "01") for part in column) for column in zip(*rows)]
    for X, Y in zip(grids, grids[1:]):
        n, m = range(len(X)), range(len(X[0]))
        need(any(switched(X, i, j, k, l) == Y for i in n for j in n for k in m for l in m), "an example in README.md")
        need(not any(switched(Y, i, j, k, l) == X for i in n for j in n for k in m for l in m), "planted error not noticed: a switch back")
        examples += 1
need(examples == 5, f"the examples in README.md: {examples} switches")
need("```text\n" + "\n".join(" ".join(map(str, row)) for row in target) + "\n```" in readme, "the target of Example 3 in README.md")
print(f"README: the {examples} switches of the examples are right")
print("ALL TESTS PASS")
