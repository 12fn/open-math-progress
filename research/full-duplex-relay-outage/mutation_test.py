#!/usr/bin/env python3
"""Run check.py on the original certificate and on altered ones, which it must reject."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
original = json.loads((root / "certificates.json").read_text())


def run(data, expected):
    result = subprocess.run([sys.executable, "-B", "-O", str(root / "check.py"), "/dev/stdin"],
                            input=json.dumps(data), text=True, capture_output=True)
    if expected is None:
        ok = result.returncode == 0 and result.stdout.endswith("PASS\n")
    else:
        ok = result.returncode == 1 and result.stderr.strip() == "REJECT: " + expected
    if not ok:
        raise RuntimeError((expected, result))


run(original, None)
for i, case in enumerate(original):
    for j, (q, lo, hi) in enumerate(case["rows"]):
        for shift in (-1, 1):
            bad = deepcopy(original)
            bad[i]["rows"][j] = [q, lo + shift, hi + shift]
            run(bad, f"{case['name']} {q} containment")
    bad = deepcopy(original)
    bad[i]["sr"] += 1
    run(bad, "parameters")
    bad = deepcopy(original)
    bad[i]["rows"].reverse()
    run(bad, "share")
print("PASS: control accepted, 24 shifted intervals and 8 altered inputs rejected")
