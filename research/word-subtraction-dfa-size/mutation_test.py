#!/usr/bin/env python3
"""Exercise the checkers as external processes, first positively, then negatively."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from copy import deepcopy
import json
import sys

ROOT = Path(__file__).resolve().parent


def invoke(name, file, rejection=None):
    result = run([sys.executable, ROOT / f"check_{name}.py", file],
                 cwd=ROOT, capture_output=True, text=True)
    if rejection is None:
        ok = result.returncode == 0 and result.stdout.startswith(f"PASS {name}:")
    else:
        ok = result.returncode == 1 and result.stderr.startswith(f"REJECT {name}: " + rejection)
    if not ok:
        sys.exit(f"Unexpected checker response: {result}")
    print((result.stdout if rejection is None else result.stderr).strip())


with TemporaryDirectory(dir=ROOT) as work:
    for name in ("layout", "seed"):
        file = ROOT / "certificates" / (name+".json")
        invoke(name, file)
        original = json.loads(file.read_text())

        def reject(change, reason):
            data = deepcopy(original)
            change(data)
            damaged = Path(work) / (name+".json")
            damaged.write_text(json.dumps(data))
            invoke(name, damaged, reason)

        if name == "layout":
            reject(lambda c: c["base"].__setitem__(0, 3), "wrong base")
            reject(lambda c: c["wires"][0].__setitem__(0, 88), "ambiguous wire")
            reject(lambda c: c["wires"][4].__setitem__(2, "n"), "Boolean gate")
            reject(lambda c: c["sum_slope_intercept"].__setitem__(1, 11570), "total length")
        else:
            reject(lambda c: c.update(seed="0"+c["seed"][1:]), "wrong initial")
            reject(lambda c: c["columns"].__setitem__(2, c["columns"][2][:-1]+"1"),
                   "recurrence failure")
print("PASS all corrupted certificates rejected for the expected reasons")
