"""Black-box tests. Each mutation starts from the unmodified certificate."""
import copy
import json
from pathlib import Path
import subprocess
import sys


original = json.loads(Path("q4.json").read_text(encoding="utf-8"))


def run(c, expected=None):
    result = subprocess.run([sys.executable, "-O", "check.py", "-"],
                            text=True, capture_output=True, input=json.dumps(c))
    if expected is None:
        if result.returncode != 0 or not result.stdout.startswith("PASS:"):
            sys.exit(f"positive control failed: {result}")
        print("PASS original")
    else:
        if result.returncode != 1 or not result.stderr.startswith("REJECT: " + expected):
            sys.exit(f"expected rejection for {expected}, got {result}")
        print(result.stderr.strip())


run(original)
c = copy.deepcopy(original)
c["vertices"][1] = 1
run(c, "vertex permutation")
c = copy.deepcopy(original)
c["isolates"][0] = 19
run(c, "vertex permutation")
c = copy.deepcopy(original)
c["vertices"][0:2] = c["vertices"][1::-1]
run(c, "magic equation")
c = copy.deepcopy(original)
c["edges_by_step"][2][0] += 1
run(c, "edge permutation")
c = copy.deepcopy(original)
row = c["edges_by_step"][1]
row[1], row[2] = row[2], row[1]
run(c, "magic equation")
c = copy.deepcopy(original)
c["valence"] -= 1
run(c, "valence")
c = copy.deepcopy(original)
c["excluded"].pop()
run(c, "missing exclusion")
c = copy.deepcopy(original)
c["excluded"][0][2:] = [4, 8]
run(c, "window has a feasible subgraph")
c = copy.deepcopy(original)
c["excluded"][1][2:] = [30, 34]
run(c, "window has a feasible subgraph")
