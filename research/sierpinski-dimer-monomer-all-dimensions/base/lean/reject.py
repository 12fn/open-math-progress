"""Mutation test of the Lean equality for dimension 5, with a positive control."""
import subprocess
import tempfile
from pathlib import Path

s = Path("lean/Finite.lean").read_text()
s = s[:s.index("theorem checked7")]
if s.count("513619,") != 1:
    raise SystemExit("unexpected input")
with tempfile.TemporaryDirectory(dir="lean") as folder:
    p = Path(folder) / "Trial.lean"
    p.write_text(s)
    subprocess.run(["lean/run",str(p)],check=True)
    p.write_text(s.replace("513619,", "513620,"))
    r = subprocess.run(["lean/run",str(p)],text=True,capture_output=True)
    log = r.stdout + r.stderr
    mismatch = "error: (kernel) application type mismatch" in log and "decide" in log
    false_goal = "Tactic `decide` proved that the proposition" in log and "is false" in log
    if r.returncode != 1 or not (mismatch or false_goal) or "513620" not in log:
        raise SystemExit("missing kernel rejection\n"+log)
    print("Lean accepted the control and rejected the corrupted d=5 count")
