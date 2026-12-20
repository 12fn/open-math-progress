"""Compare Singular's reduced GB (computed from scratch by elimination) with the
grinder's certificate rules x_i x_j - x_k x_l. Usage: compare.py tree char"""
import json, re, sys
from collections import Counter

tree, char = sys.argv[1], sys.argv[2]
mine = json.load(open(f"{tree}_cols.json"))
cert = json.load(open(f"../certificates/{tree}.json"))
assert [c[:4] for c in cert["columns"]] == mine["columns"], "column order differs"
assert [c[4] for c in cert["columns"]] == mine["weights"], "weights differ"


def mono(s):
    c = Counter()
    for v, e in re.findall(r"x\((\d+)\)(?:\^(\d+))?", s):
        c[int(v)] += int(e or 1)
    return tuple(sorted(c.elements()))


gb = set()
degs = Counter()
for line in open(f"{tree}_gb_char{char}.txt"):
    line = line.strip().replace(" ", "")
    if not line:
        continue
    # binomial lead - tail (char 2 prints '+')
    m = re.fullmatch(r"(-?)([^+-]+)([+-])([^+-]+)", line)
    assert m, line
    lead, tail = mono(m.group(2)), mono(m.group(4))
    degs[(len(lead), len(tail))] += 1
    gb.add((lead, tail))
theirs = {((i, j), (k, l)) for i, j, k, l in cert["reductions"]}
print(tree, "char", char, "GB size", len(gb), "degree profile", dict(degs))
print("identical to certificate reductions:", gb == theirs,
      "| only-mine", len(gb - theirs), "only-theirs", len(theirs - gb))
