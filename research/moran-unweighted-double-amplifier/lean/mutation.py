"""Run after ./rebuild. A perturbed symmetric pair must fail its row check."""
from pathlib import Path
import subprocess
import tempfile

base = Path(__file__).resolve().parent
program = """import Data
open Moran
def changed : Input := ⟨data.nb, fun b i j =>
  data.coeff b i j + (if (i.val == 15 && j.val == 80) || (i.val == 80 && j.val == 15)
    then 100 else 0)⟩
set_option maxHeartbeats 0
set_option maxRecDepth 100000
example : changed.row RULE 15 = true := by decide +kernel
"""
for b in ['true','false']:
    with tempfile.NamedTemporaryFile(dir=base, prefix="Fault", suffix=".lean", mode="w") as f:
        f.write(program.replace("RULE", b))
        f.flush()
        r = subprocess.run(["./run",Path(f.name).name], cwd=base, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(r.stdout)
        if r.returncode != 1 or "is false" not in r.stdout:
            raise RuntimeError("expected a failed decision")
