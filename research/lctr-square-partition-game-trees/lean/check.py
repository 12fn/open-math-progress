"""Rebuild proof sources, check the axiom reports, then corrupt a theorem."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
modules = ["Rectangle", "Rows", "Game", "Mixture", "Conjecture27"]

with TemporaryDirectory(dir=here) as tmp:
    root = Path(tmp)
    os.environ["TMPDIR"] = tmp
    for file in ["run", "lean-toolchain"] + [m + ".lean" for m in modules]:
        shutil.copy(here / file, root / file)
    subprocess.run(["./run", "--version"], cwd=root, check=True)
    for module in modules:
        print("Checking", module, flush=True)
        result = subprocess.run(["./run", "-DwarningAsError=true", "-o",
                                 module + ".olean", module + ".lean"],
                                cwd=root, text=True, stdout=subprocess.PIPE)
        if result.stdout:
            print(result.stdout, end="")
        result.check_returncode()
    for name in ("conjecture27", "square_counts", "square_area", "node_relation", "sharp_bounds"):
        expected = f"'LCTR.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in result.stdout.splitlines():
            raise SystemExit(f"Missing or unexpected axiom report for {name}")
    print("PASS clean build and axiom checks")

    # Change just the integer in the theorem statement, leaving its proof intact.
    source = (root / "Conjecture27.lean").read_text()
    before = "downright (square n) + 1 = (2*n).choose n"
    after = "downright (square n) + 2 = (2*n).choose n"
    if source.count(before) != 1:
        raise SystemExit("Could not identify mutation target")
    (root / "Mutant.lean").write_text(source.replace(before, after))
    result = subprocess.run(["./run", "Mutant.lean"], cwd=root, capture_output=True, text=True)
    if result.returncode != 1 or "error" not in result.stdout or "square_counts" not in result.stdout:
        raise SystemExit(f"Unexpected mutation result: {result}")
    print("PASS Lean rejected the changed square count")
