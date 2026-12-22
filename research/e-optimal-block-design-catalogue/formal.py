"""Regenerate Lean inputs in memory for comparison, run Lean and test a corrupt witness."""

import os, subprocess, sys, re
from pathlib import Path
from tempfile import TemporaryDirectory
from mutation import switch
from check import require, load

base = Path(__file__).resolve().parent
os.chdir(base)
sys.path.insert(0, str(base / "lean"))
import generate as gen


def lean(p):
    return subprocess.run(
        ["lean", "-j1", p],
        cwd="lean",
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        env=dict(os.environ, LEAN_NUM_THREADS="1"),
    )


for name, source in gen.outputs.items():
    require((base / "lean" / name).read_text() == source, "out of sync", name)
    result = lean(name)
    require(result.returncode == 0, result.stdout[:1000])
    names = re.findall(r"^#print axioms (\w+)", source, re.M)
    reports = re.findall(r"'Morgan\.(\w+)' depends on axioms: \[(.*?)\]", result.stdout)
    require([x for x, y in reports] == names, "axiom report", result.stdout[:500])
    axioms = {a for x, y in reports for a in y.split(", ")}
    require(axioms <= {"propext", "Quot.sound", "Classical.choice"}, axioms)
    print(name, len(names), "axiom reports", sorted(axioms), flush=True)

with TemporaryDirectory(dir=base / "lean") as folder:
    name = "10-6-5-30-g19"
    p = Path(folder) / "Mutant.lean"
    text = (base / "lean/Header.txt").read_text()
    p.write_text(
        text + gen.render(name, gen.cases[name], switch(load(name))) + "end Morgan\n"
    )
    r = lean(p)
    require(
        r.returncode != 0
        and "proved that the proposition" in r.stdout
        and "is false" in r.stdout,
        "unexpected Lean mutation response",
        r.stdout[:500],
    )
    print("Lean rejected a G19 pair switch")
