"""Verify the link to the text certificates and test both Lean checks on bad data."""
from itertools import permutations
from pathlib import Path
import re
import subprocess

source = Path("lean/Main.lean").read_text()


def entries(label):
    region = source.split("def " + label + " ", 1)[1]
    body = region.split("[", 1)[1].split("].getD", 1)[0]
    return body, [int(x) for x in body.split(",")]


w_text, w = entries("weight")
o_text, offset = entries("offset")
if w != [0] + list(map(int, Path("cert/weights.txt").read_text().split())):
    raise ValueError("Lean and text weights differ")

expected = {0: 0}
for line in Path("cert/starters.txt").read_text().splitlines():
    for a, b, c in permutations(map(int, line.split())):
        d = (b-a) % 21
        if expected.setdefault(d, (c-a) % 21) != (c-a) % 21:
            raise ValueError("inconsistent starters")
if offset != [expected[d] for d in range(21)]:
    raise ValueError("Lean and text designs differ")
print("Lean constants agree with both certificates.")

# Keep the global weight sum fixed, but make the score of 0,1,10 negative.
w[1] -= 1
w[2] += 1
# Relabel the design by multiplication by 2. Its table identities still hold.
doubled = [2*offset[(11*d) % 21] % 21 for d in range(21)]
bad = source.replace(w_text, ",".join(map(str, w)))
bad = bad.replace(o_text, ",".join(map(str, doubled)))

# Both damaged tables go through the ordinary Lean frontend. Require errors
# at the specific kernel decisions, not a missing import or a parse error.
p = subprocess.run(["bash", "lean/check.sh", "--stdin"], input=bad,
                   text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
errors = re.findall(r"^.*?:(\d+):\d+: error.*$", p.stdout, re.M)
locations = []
for name in ("localBound", "six"):
    decision = bad.index("decide +kernel", bad.index("theorem " + name + " "))
    locations.append(str(1 + bad[:decision].count("\n")))
if (p.returncode != 1 or sorted(errors) != sorted(locations)
        or p.stdout.count("is false") != 2):
    raise RuntimeError("Expected two false propositions at lines "
                       + str(locations) + "\n" + p.stdout)
print("Lean rejected both mutations at localBound and six.")
