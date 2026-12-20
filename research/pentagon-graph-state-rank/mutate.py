"""Run the standalone checker on a control and single-field corruptions."""
import json
from copy import deepcopy
from subprocess import run
import sys


def trial(data, expected):
    p = run([sys.executable, "check.py", "-"], input=json.dumps(data),
            text=True, capture_output=True)
    if expected is None:
        if p.returncode or not p.stdout.startswith("PASS:"):
            sys.exit("control failed: " + p.stderr)
    elif p.returncode != 1 or not p.stderr.startswith("REJECT: " + expected):
        sys.exit(f"expected rejection for {expected}, got {p!r}")


with open("certificate.json") as stream:
    good = json.load(stream)
trial(good, None)
counts = {}
def corrupt(path, value, reason):
    data = deepcopy(good)
    obj = data
    for key in path[:-1]:
        obj = obj[key]
    obj[path[-1]] = value
    trial(data, reason)
    counts[reason] = counts.get(reason, 0) + 1


for i, (w, word) in enumerate(good['terms']):
    corrupt(['terms', i, 0], -w, "upper amplitude")
    for k, ch in enumerate(word):
        flip = ch.translate(str.maketrans("01+-", "10-+"))
        corrupt(['terms', i, 1], word[:k] + flip + word[k+1:], "upper amplitude")
for i, row in enumerate(good['decoder8']):
    for k, x in enumerate(row):
        corrupt(['decoder8', i, k], -x, "decoder shift")
for key, (even, odd, score) in good['masks'].items():
    for j, flags in enumerate((even, odd)):
        for k, flag in enumerate(flags):
            corrupt(['masks', key, j, k], 1-flag, "support")
    corrupt(['masks', key, 2], (score+1) % 5, "support")
for n, bound in enumerate(good['demand']):
    corrupt(['demand', n], bound-1, "demand")
corrupt(['capacity'], good['capacity']+1, "capacity")
print("PASS: control accepted, corruptions rejected for the expected reason")
print(counts, "total", sum(counts.values()))
