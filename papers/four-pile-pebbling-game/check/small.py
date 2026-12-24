"""The finite cases k = 2 and k = 3 of the theorems, and direct tests for further small k and other numbers of piles."""
from itertools import permutations
from pathlib import Path

from layers import layers, need, paired


def labelled(k, limit):
    """The rule of the game applied to all ordered quadruples, without any use of symmetry. Compared with layers()."""
    prev = set()
    moves = list(permutations(range(4), 2))
    for m, L in layers(k, 4, limit):
        losses = set()
        for a in range(m + 1):
            for b in range(m - a + 1):
                for c in range(m - a - b + 1):
                    x = (a, b, c, m - a - b - c)
                    for i, j in moves:
                        if x[i] > k:
                            y = list(x)
                            y[i] -= k + 1
                            y[j] += k
                            if tuple(y) in prev:
                                break
                    else:
                        losses.add(x)
        need(losses == {p for x in L for p in permutations(x)}, f"two methods differ at k={k}, m={m}")
        yield m, L
        prev = losses


for k, limit in [(1, 23), (2, 21), (3, 34), (4, 35), (5, 46)]:
    rows = []
    for m, L in labelled(k, limit):
        if k in (1, 2, 4):
            need((not L) == (m == limit), f"threshold for k={k}")
        elif m % 2 == 0:
            others = [x for x in sorted(L) if not paired(x)]
            pairs = {(m // 2 - i,) * 2 + (i,) * 2 for i in range(m // 4 + 1)}
            need(pairs <= L, "a paired position wins")
            rows += [(m,) + x for x in others]
            last = bool(others)
    if k in (3, 5):
        need(not last and rows[-1][0] == limit - 2, f"base for k={k}")
        print(f"k={k}: at total {limit} exactly the paired positions lose. "
              f"Last unpaired loss on an even total: {rows[-1][1:]}, total {rows[-1][0]}")
    else:
        print(f"k={k}: first total without a losing position: {limit}")
    if k == 3:
        text = "m,A,B,C,D\n" + "".join(",".join(map(str, x)) + "\n" for x in rows)
        need(Path("k3.csv").read_text() == text, "list for k=3")
        print(f"k=3: {len(rows)} unpaired losing positions on even totals, equal to k3.csv")

for k in range(4, 16):
    end = 7 * k + 7 if k % 2 == 0 else 8 * k + 6
    for m, L in layers(k, 4, end):
        if m < end:
            need(L, "early threshold")
        if m == end - 2:
            need(any(not paired(x) for x in L), "sharpness")
    if k % 2:
        need(L == {(end // 2 - i,) * 2 + (i,) * 2 for i in range(end // 4 + 1)}, "base")
        print(f"k={k}: only paired positions lose at total {end}, not so at {end - 2}")
    else:
        need(not L, "threshold")
        print(f"k={k}: threshold {end}")

for n, answers in [(3, [7, 13, 19, 25, 31, 37]), (5, [7, 15, 21, 27, 33, 39]), (6, [13, 21, 35, 37]), (7, [9, 17, 25])]:
    for k, end in enumerate(answers, 1):
        need(next(m for m, L in layers(k, n, end) if not L) == end, "other piles")
    print(f"{n} piles, k=1,2,...: thresholds {answers}")
