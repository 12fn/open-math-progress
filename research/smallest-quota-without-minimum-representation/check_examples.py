#!/usr/bin/env python3
"""Check the parts of the proof that are done by hand: the example, the list for quota 12, the tables for quotas 2 to 5.

Only the standard library and whole numbers. The tables are read from PROOF.md.
"""
import itertools
import os
import re
import sys


def need(condition, message):
    if not condition:
        print("FAILED: " + message)
        sys.exit(1)


def winners(q, w):
    """For every group of players (as a bit pattern): does it win?"""
    total = [0]
    for x in w:
        total += [t + x for t in total]
    return [t >= q for t in total]


def quota_range(game, x):
    """(largest total of a losing group, smallest total of a winning group) for the weights x."""
    total = [0]
    for y in x:
        total += [t + y for t in total]
    return (max(t for t, g in zip(total, game) if not g), min(t for t, g in zip(total, game) if g))


# 1. The example.
example = [7, 6, 6, 4, 4, 4, 3, 2]
game = winners(12, example)
swapped = [7, 6, 6, 4, 4, 4, 2, 3]
need(winners(12, swapped) == game, "the exchange of 3 and 2 changes the game")
print("example [12; 7,6,6,4,4,4,3,2]: the weights 3 and 2 can be exchanged")
smallest = [min(a, b) for a, b in zip(example, swapped)]
lose, win = quota_range(game, smallest)
need((lose, win) == (11, 11), "the example with 2, 2 is not as described")
print("with the weights 7,6,6,4,4,4,2,2 a losing group has", lose, "and a winning group has", win)

# All representations with total at most 36, up to the order of equal weights. A choice is dropped early only if one
# losing group already has at least the total of a winning group (each line names the two groups).
found = []
S = 36
for a, b in itertools.product(range(S + 1), repeat=2):                       # players of weight 3 and 2
    for c1 in range(max(a, b) + 1, S + 1):                                   # 4+4+4 wins, 4+4+3 and 4+4+2 lose
        if a + b <= c1 or a + b + 3 * c1 > S:                                # 7+3+2 wins, 7+4 loses
            continue
        for c2 in range(c1, min(a + b, S + 1)):
            for c3 in range(c2, min(a + b, S + 1)):
                for e1 in range(a + b + 1, S + 1):                           # 6+6 wins, 6+3+2 loses
                    for e2 in range(e1, S + 1):
                        rest = S - (a + b + c1 + c2 + c3 + e1 + e2)
                        if rest < e2:
                            break
                        for f in range(e2 + 1, rest + 1):                    # 7+3+2 wins, 6+3+2 loses
                            x = [f, e2, e1, c3, c2, c1, a, b]
                            lose, win = quota_range(game, x)
                            if lose < win:
                                found.append((sum(x), lose + 1, win, x))
need(sorted(found) == [(36, 12, 12, swapped), (36, 12, 12, example)], "other representations with total at most 36")
print("representations with total at most 36:", " and ".join(str(x) for _, _, _, x in sorted(found, reverse=True)))

# 2. The list for quota 12: the smallest member of each of the 54 boxes.
sums = {0}
for x in (4, 6, 7, 8, 10, 11, 12):
    sums |= {s + k * x for s in sums for k in range(1, 4)}
need(9 not in sums, "9 is a sum")
tested = 0
for n7, n8, n10, n11 in itertools.product((1, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)):
    head = [8] * n8 + [7] * n7 + [6, 6, 4, 4, 4]
    g = winners(12, [11] * n11 + [10] * n10 + head + [3, 2])
    need(g == winners(12, [11] * n11 + [10] * n10 + head + [2, 3]), "the exchange of 3 and 2 changes a game of the list")
    need(g == winners(12, [10] * (n11 + n10) + head + [3, 2]), "writing 10 for 11 changes a game of the list")
    lose, win = quota_range(g, [10] * (n11 + n10) + head + [2, 2])
    need(lose >= win, "the smallest single weights represent a game of the list")
    tested += 1
print("quota 12:", tested, "games of the list tested, 3 and 2 can be exchanged, 10 can be written for 11")

# 3. The tables for the quotas 2 to 5 in PROOF.md. Numbers of players from 0 to 6 of each weight. No limit in the tables
# is above 4, and more than 5 players of one weight change nothing: any 5 of them win in both representations.
TOP = 6
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, "PROOF.md"), encoding="utf-8") as f:
    text = f.read()


def limits(cell):
    if cell == "any":
        return 0, TOP
    if cell[0] == "≤":
        return 0, int(cell[1:])
    if cell[0] == "≥":
        return int(cell[1:]), TOP
    return int(cell), int(cell)


def group(entry):
    return [] if entry == "–" else [int(x) for x in entry.split("+")]


for q in (2, 3, 4, 5):
    part = text.split("**Quota %d**" % q)
    need(len(part) == 2, "table for quota %d not found" % q)
    lines = part[1].strip().split("\n")[2:]
    rows = []
    for line in lines:
        if not line.startswith("|"):
            break
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        need(len(cells) == q, "bad row in the table for quota %d" % q)
        box = [limits(c) for c in cells[:-1]]
        reason = cells[-1]
        same = re.fullmatch(r"same as quota (\d+), (.*)", reason)
        if same:
            new = {int(a): int(b) for a, b in (x.split("→") for x in same[2].split(", "))}
            need(int(same[1]) < q, "the quota is not smaller")
            rows.append((box, int(same[1]), new))
        else:
            need(reason.startswith("exchange "), "unknown reason: " + reason)
            groups = {}
            for entry in reason[len("exchange "):].split("; "):
                v, rest = entry.split(": ")
                U, R = rest.split(" / ")
                groups[int(v)] = [(group(U), group(r)) for r in R.split(" or ")]
                need(all(sum(u) == int(v) - 1 and sum(r) == q - int(v) for u, r in groups[int(v)]), "wrong totals")
            rows.append((box, 0, groups))
    counts = [n for n in itertools.product(range(TOP + 1), repeat=q - 1)
              if sum((i + 1) * k for i, k in enumerate(n)) >= q]
    used = [0] * len(rows)
    for n in counts:
        hit = [i for i, (box, _, _) in enumerate(rows) if all(a <= k <= b for k, (a, b) in zip(n, box))]
        need(hit, "quota %d: the case %s is missing" % (q, n))
        for i in hit:
            used[i] += 1
            if rows[i][1] == 0:
                for v in range(1, q):
                    if n[v - 1]:
                        free = [k - (1 if u + 1 == v else 0) for u, k in enumerate(n)]
                        need(any(all((U + R).count(u + 1) <= free[u] for u in range(q - 1)) for U, R in rows[i][2][v]),
                             "quota %d, row %d: no exchange for weight %d in the case %s" % (q, i + 1, v, n))
    for i, (box, Q, new) in enumerate(rows):
        need(used[i] > 0, "an empty row")
        if Q:
            for k in itertools.product(*[range(b + 1) for _, b in box]):
                old_total = sum((j + 1) * m for j, m in enumerate(k))
                new_total = sum(new[j + 1] * m for j, m in enumerate(k) if m)
                need((old_total >= q) == (new_total >= Q), "quota %d, row %d: not the same game" % (q, i + 1))
    print("quota %d: %d rows, %d cases, no case is missing, every row is right" % (q, len(rows), len(counts)))
print("ALL TESTS PASSED")
