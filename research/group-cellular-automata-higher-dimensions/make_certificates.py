"""Generate illustrative finite test vectors by closed formulas only."""
from pathlib import Path
from math import comb
import json

folder = Path(__file__).resolve().parent / "certificates"
folder.mkdir(exist_ok=True)


def coefficient(t, a, b):
    if min(a, b, t - a - b) < 0:
        return "0"
    return str(comb(t, a) * comb(t - a, b) % 4)


def z4(t):
    return ["".join(coefficient(t, t - m, n - t) for n in range(2*t + 1))
            for m in range(2*t + 1)]


def particles(t):
    row = []
    for u in (0, 1):
        first = (t + 1 - u) // 2
        second = t - first
        j = (u + t) % 2
        i0, i1 = j, -j
        # One-line permutations, names after conjugation by (01) precomputed.
        pair = ("210", "021") if j == 0 else ("120", "201")
        row.append([u, i0 - first, i1 + second, pair[first % 2]])
    return row


for name, func, end in [("z4", z4, 40), ("s3x2", particles, 100)]:
    (folder/(name+".json")).write_text(
        "[\n" + ",\n".join(json.dumps(func(t), separators=(",", ":"))
                          for t in range(end+1)) + "\n]\n", encoding="ascii")
