"""Render exact statements from targets.json and the designs. Run from project root.

The eight 12-block designs are read back from Designs.lean and checked against
their targets before they are rendered again.
"""

from pathlib import Path
import sys

sys.path.insert(0, ".")
from check import *

G = targets()


def render(name, args, B):
    v, q, k, b, D = args
    r = b * k // v
    l = r * (k - 1) // (v - 1)
    rows = [sum(1 << h for h, S in enumerate(B) if i in S) for i in range(v)]
    T = [[l + x for x in row[i + 1 :]] for i, row in enumerate(D)]
    tag = "d" + name.replace("-", "_")
    return f"""theorem {tag} : ∃ rows, realizes {v} {b} {k} {r}
    {T} rows = true := by
  refine ⟨{rows}, ?_⟩
  decide +kernel
#print axioms {tag}

"""


cases = dict(instances(G))
names = list(cases)
s = Path("lean/Header.txt").read_text()
for name in names:
    s += render(name, cases[name], load(name))
for g, B in sorted(early().items()):
    verify(B, 10, 6, 5, 12, G[10, 6][g])
    s += render(f"10-6-5-12-g{g}", (10, 6, 5, 12, G[10, 6][g]), B)
outputs = {"Designs.lean": s + "end Morgan\n"}
s = Path("lean/Bound.txt").read_text()


def exclude(v, q, k, b, g, S):
    r = b * k // v
    l = r * (k - 1) // (v - 1)
    D = G[v, q][g]
    nums = [l + D[i][j] for i, j in combinations(S, 2)]
    a = len(S) * r // b
    name = f"no_{v}_{q}_{k}_{b}_g{g}"
    return f"""-- Subset {list(S)}, unordered pairs in lexicographic order.
theorem {name} : ¬ feasible {b} {len(S) * r} (List.sum {nums}) := by
  apply exclude {a}
  decide +kernel
#print axioms {name}

"""


for b in (12, 30, 48, 66):
    for g, D in G[10, 6].items():
        value, T = slack(D, b)
        if value < 0:
            s += exclude(10, 6, 5, b, g, T)
for v, q, k, b, size in [
    (13, 4, 5, 26, 5),
    (14, 3, 7, 14, 6),
    (14, 5, 7, 6, 5),
    (14, 5, 7, 32, 5),
]:
    s += exclude(v, q, k, b, 1, range(size))
outputs["Bound.lean"] = s + "end Morgan\n"
if __name__ == "__main__":
    for f, text in outputs.items():
        (Path("lean") / f).write_text(text)
