#!/usr/bin/env python3
"""Send corrupt copies to the same standalone checker used for the original."""
from pathlib import Path
from copy import deepcopy
import json
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
source = here / "certificate.json"
good = json.loads(source.read_text())
subprocess.run([sys.executable, here/"check.py", source], check=True)
changes = {
    "curing": [1, 2],
    "adjacency": [[0, 1], [0, 0]],
    "initial_in_endemic_units": [1, 1],
    "equilibrium_in_endemic_units": [1, 0],
    "phase_projection": "1/3",
    "difference_decay_ascending": [0, 2],
    "projection_square_coefficient": "1/3",
    "square_remainder": [["1/4", [1, -1, -2]]],
    "threshold_transverse_area": "1/3",
    "threshold_mean_area": "1/4",
    "threshold_total": "1/4",
}
if changes.keys() != good.keys():
    sys.exit("Missing mutation")
with tempfile.TemporaryDirectory(dir=here) as tmp:
    path = Path(tmp)/"bad.json"
    for key, value in changes.items():
        bad = deepcopy(good)
        bad[key] = value
        path.write_text(json.dumps(bad))
        p = subprocess.run([sys.executable, here/"check.py", path], capture_output=True, text=True)
        if p.returncode != 1 or not p.stderr.startswith("REJECT "):
            sys.exit("Mutation test failed for " + key)
        print(key, p.stderr.strip())
