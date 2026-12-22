#!/bin/bash
set -euo pipefail
systemd-run --user --scope -q -p MemoryMax=8G python3 -B check.py
systemd-run --user --scope -q -p MemoryMax=8G python3 -B small.py
systemd-run --user --scope -q -p MemoryMax=8G python3 -B - <<'PY'
from answer import answer
from check import actual
from construct import records
from itertools import zip_longest

alphabet = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
with open("orders.txt") as data:
    for record, line in zip_longest(records(), data):
        kind, n, orders = record
        fields = [kind, str(n)]+["".join(alphabet[i] for i in order) for order in orders]
        assert fields == line.split()
print("All constructed systems reproduced.")
for m, d in [(2, 20), (3, 1), (5, 2), (6, 2), (7, 2), (9, 30),
             (10, 4), (12, 300), (17, 8), (19, 10), (31, 21)]:
    q, p, build = answer(m, d)
    data = list(build())
    assert 0 < len(data) <= d and len(actual(m, p, data)) == q
print("Calculator checks passed.")
PY
report=$(bash lean.sh)
printf '%s\n' "$report"
for theorem in exact_packing realize_matching path_matching_iff; do
  grep -Fxq "'Stumps.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" <<<"$report"
done
