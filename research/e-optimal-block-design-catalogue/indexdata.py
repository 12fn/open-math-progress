"""Render the minimal-count catalogue from verified block records."""

import csv
from io import StringIO
from collections import Counter
from itertools import combinations


def index(G, early, base, other, periods):
    out = StringIO()
    write = csv.writer(out, lineterminator="\n").writerow
    write(
        [
            "v",
            "q",
            "k",
            "graph",
            "first_b",
            "period",
            "r",
            "lambda",
            "pair_histogram",
            "first_witness",
            "simple_30",
        ]
    )

    def record(v, q, k, b, g):
        r = b * k // v
        lam = r * (k - 1) // (v - 1)
        D = G[v, q][g]
        hist = Counter(lam + D[i][j] for i, j in combinations(range(v), 2))
        summary = " ".join(f"{a}x{c}" for a, c in sorted(hist.items()))
        cert = f"cert/{v}-{q}-{k}-{b}-g{g}.json"
        if v == 10 and b == 12:
            cert = f"source/v10-q6-k5-b12-ext1.igm.txt.bz2#v10-b12-k5-g{g}"
        thirty = f"cert/10-6-5-30-g{g}.json" if v == 10 and b <= 30 else ""
        write([v, q, k, g, b, periods[v, k], r, lam, summary, cert, thirty])

    for g in G[10, 6]:
        record(10, 6, 5, 12 if g in early else base(g), g)
    for v, q, k, b in other:
        for g in G[v, q]:
            record(v, q, k, b, g)
    return out.getvalue()
