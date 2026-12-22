#!/usr/bin/env python3
"""Exercise the checker CLI, including rejection of a corrupted input law."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
cert = json.loads((root / "certificate.json").read_text())


def run(obj, expected):
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        path = Path(tmp) / "test.json"
        path.write_text(json.dumps(obj))
        proc = subprocess.run([sys.executable, "-O", str(root / "check.py"), str(path)],
                              capture_output=True, text=True)
        if expected is None:
            if proc.returncode or "PASS" not in proc.stdout:
                sys.exit("valid control failed: " + proc.stderr)
        elif proc.returncode != 1 or "REJECT: " + expected not in proc.stderr:
            sys.exit("unexpected mutation outcome: " + str(proc))


run(cert, None)
for key, val in [
    (("counts",), [2, 1, 4, 2, 3, 4, 3, 1]),
    (("counts",), [0, 3, 4, 2, 3, 4, 3, 1]),
    (("table7", "jointNegativePower"), "3"),
    (("parity",), [23, 23]),
    (("ratios", 2, 3), "33/35"),
    (("positive", "roundedBits", 0), "0.03395555"),
    (("signedExcessPower",), "1"),
    (("positive", "overlap"), ["010"]),
    (("misinformation", "singleSB"), ["00", "11"]),
    (("positive", "excessPower"), "2"),
    (("misinformation", "excessPower"), "1")
]:
    obj = deepcopy(cert)
    parent = obj
    for part in key[:-1]:
        parent = parent[part]
    parent[key[-1]] = val
    reason = "certificate disagrees"
    if key == ("counts",):
        reason = "three-factor interaction" if val[0] else "full support"
    run(obj, reason)
    print("Rejected", key, val)
