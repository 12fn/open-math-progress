#!/usr/bin/env python3
"""Check rejection of perturbed certificates in fresh interpreter processes."""
from pathlib import Path
from copy import deepcopy
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

root = Path(__file__).resolve().parent
src = root / "certificate.json"
clean = json.loads(src.read_text())

def run(path):
    return subprocess.run([sys.executable, "-I", str(root / "check.py"), str(path)],
                          text=True, capture_output=True, cwd=root)

if run(src).returncode:
    sys.exit("Unmodified certificate did not pass")

cases = [
    (["source",3], 1, "generating function"),
    (["tame",2,1], -1, "weight"),
    (["step",0], 1, "weight"),
    (["basis",2,"C",1], 1, "basis divisor"),
    (["basis",0,"e"], 1, "2 exponent"),
    (["twice",1,2], 1, "initial valuation"),
    (["twice",0,1], 7, "principal part mismatch"),
    (["twice",11,5], 1, "principal part mismatch"),
]
with TemporaryDirectory(dir=root) as tmp:
    target = Path(tmp)/"bad.json"
    for keys,delta,reason in cases:
        obj = deepcopy(clean)
        parent = obj
        for key in keys[:-1]:
            parent = parent[key]
        parent[keys[-1]] += delta
        target.write_text(json.dumps(obj))
        p = run(target)
        if p.returncode != 1 or not p.stderr.startswith("REJECT:") or reason not in p.stderr:
            sys.exit(f"Unexpected result for {keys}: {p.stdout} {p.stderr}")
        print(keys, p.stderr.strip())
print("PASS")
