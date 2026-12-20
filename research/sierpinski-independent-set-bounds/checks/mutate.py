#!/usr/bin/env python3
"""Exercise the standalone verifier as an external program with modified JSON."""
import copy
import json
from pathlib import Path
import subprocess
import sys


def run():
    folder = Path(__file__).resolve().parent
    original = json.loads((folder / "certificate.json").read_text(encoding="utf-8"))

    def check(cert, reason=None):
        proc = subprocess.run([sys.executable, "-B", str(folder / "verify.py"), "/dev/stdin"],
                              input=json.dumps(cert), text=True, capture_output=True)
        if reason is None:
            if proc.returncode != 0:
                sys.exit(proc.stderr)
            print(proc.stdout, end="")
            return
        if proc.returncode != 1 or not proc.stderr.startswith("REJECT: " + reason):
            sys.exit(f"unexpected response to mutation: {proc}")
        print(proc.stderr.strip(), "(expected)")

    check(original)
    altered = copy.deepcopy(original)
    altered["rows"][0]["v"][0] += 1
    check(altered, "pattern mismatch")
    altered = copy.deepcopy(original)
    altered["rows"][0]["lower"] += 1
    check(altered, "endpoint rounding")
    altered = copy.deepcopy(original)
    altered["rows"][-1]["upper"] -= 1
    check(altered, "endpoint rounding d=5 m=4")
    altered = copy.deepcopy(original)
    altered["rows"].pop()
    check(altered, "coverage")


if __name__ == "__main__":
    run()
