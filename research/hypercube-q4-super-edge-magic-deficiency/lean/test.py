"""Run Lean on the proof, check its dependencies, then test a swapped table."""
from pathlib import Path
import subprocess
import sys


def lean(*args, stdin=None):
    return subprocess.run(["lean/check.sh", *args], text=True, input=stdin,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


ok = lean()
print(ok.stdout, end="")
if ok.returncode != 0 or "4.33.1," not in ok.stdout:
    sys.exit("Lean version or proof check failed")
for name in ("sizes", "complete", "simple", "upper", "lower", "deficiency_eq_three"):
    line = f"'Q4.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if line not in ok.stdout.splitlines():
        sys.exit(f"unexpected dependencies for {name}")

src = Path("lean/Q4.lean").read_text(encoding="utf-8")
needle = "[1, 3, 6, 5,"
if src.count(needle) != 1:
    sys.exit("could not locate the vertex table")
bad = lean("--stdin", stdin=src.replace(needle, "[3, 1, 6, 5,"))
if not (bad.returncode == 1 and "Tactic `decide` proved" in bad.stdout
        and "exampleEdge" in bad.stdout and "is false" in bad.stdout):
    sys.exit(f"expected rejection of the mutated edge permutation, got {bad}")
print("PASS: Lean rejected the transposed vertex labels at the edge permutation check")
