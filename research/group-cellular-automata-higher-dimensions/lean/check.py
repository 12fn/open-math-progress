#!/usr/bin/env python3
"""Fresh, sequential kernel check and a negative test. No writes to FC."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

os.chdir(Path(__file__).resolve().parent)
subprocess.run(["./run", "--version"], check=True)
with tempfile.TemporaryDirectory(dir=".") as build:
    os.environ["LEAN_BUILD"] = str(Path(build).resolve())
    reports = []
    for name in ("Auto", "Linear", "Group", "Part", "Space", "Theorem", "Statement"):
        path = Path(name + ".lean")
        source = path.read_text()
        if re.search(r"\b(sorry|admit|native_decide|axiom|implemented_by|extern)\b", source):
            raise SystemExit("forbidden Lean token in " + name)
        print("Checking", path, flush=True)
        res = subprocess.run(["./run", "-o", Path(build)/(name+".olean"), path],
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if res.stdout:
            print(res.stdout, end="", flush=True)
        res.check_returncode()
        reports.extend(res.stdout.splitlines())
    for thm in ("answer", "higher_dimensions", "part_spec", "cone", "words"):
        line = f"'GCA.{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if line not in reports:
            raise SystemExit("unexpected axiom report for " + thm)
    if "'problem_9_10' depends on axioms: [propext, Classical.choice, Quot.sound]" not in reports:
        raise SystemExit("unexpected public axiom report")
    source = Path("Theorem.lean").read_text()
    before = "(x (some i) : ℤ) - ((ρ:ℤ)"
    if source.count(before) != 1:
        raise SystemExit("mutation point missing or ambiguous")
    with tempfile.NamedTemporaryFile("w", prefix="Mutated", suffix=".lean", dir=".") as f:
        f.write(source.replace(before, before.replace(" - ", " + ")))
        f.flush()
        bad = subprocess.run(["./run",Path(f.name).name], text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if bad.returncode != 1 or "error: unsolved goals" not in bad.stdout:
            raise SystemExit("unexpected response to corrupted shear\n" + bad.stdout)
        print("PASS. Lean rejected the reversed shear.")
