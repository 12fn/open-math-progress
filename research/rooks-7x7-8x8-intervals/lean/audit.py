#!/usr/bin/env python3
"""Check the source proof and dependency lists. Then try two false finite claims."""
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
src = (here / "Rooks.lean").read_text(encoding="utf-8")


def check(clean=True, data=None):
    cmd = ["bash", "run.sh", "Rooks.lean" if clean else "--stdin"]
    return subprocess.run(cmd, cwd=here, input=data, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


good = check()
print(good.stdout, end="")
good.check_returncode()
deps = re.findall(r"'Rooks\.(\w+)' depends on axioms: \[([^\]]*)\]", good.stdout)
if {name for name, _ in deps} != {"no_four_equal", "seven", "eight", "item7", "minimum_eight"}:
    raise SystemExit("missing or unexpected dependency report")
for name, ax in deps:
    if set(ax.split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("unexpected dependencies in " + name)

# Use the actual definitions, with two corruptions, and omit downstream
# theorems to isolate the diagnostics for the two kernel decisions.
prefix = src[:src.index("theorem one_exhausted_8")]
witness = src[src.index("def used :"):src.index("theorem minimum_eight")]
changed = prefix.replace("¬ OneTest 7", "¬ OneTest 6") + witness.replace(
    "{1,2,5,6}", "{1,2,3,4}") + "end Rooks\n"
bad = check(False, changed)
if (bad.returncode != 1 or bad.stdout.count("is false") != 2 or
        "OneTest 6" not in bad.stdout or "bin exampleBoard" not in bad.stdout):
    print(bad.stdout)
    raise SystemExit("expected two specific failed kernel decisions")
print("PASS: Lean rejected the changed size and changed witness")
