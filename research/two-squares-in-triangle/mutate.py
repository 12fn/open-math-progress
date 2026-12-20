#!/usr/bin/env python3
"""Black-box tests of check.py. No checker imports or in-place file changes."""
import copy
from fractions import Fraction
import json
import subprocess
import sys


def check(obj, error=None):
    res = subprocess.run([sys.executable, "check.py", "-"], text=True,
                         input=json.dumps(obj), capture_output=True, check=False)
    if error is None:
        ok = res.returncode == 0 and res.stdout.startswith("PASS ")
    else:
        ok = res.returncode == 1 and res.stderr.strip() == "REJECT " + error
    if not ok:
        raise RuntimeError((obj, error, res.returncode, res.stdout, res.stderr))


with open("certificate.json", encoding="utf-8") as stream:
    original = json.load(stream)
check(original)
for key, value, why in [
    ("q", [-3, -2], "wrong one-square bound"),
    ("sum", [18, "-10000000000000000001/1000000000000000000"], "wrong objective"),
    ("floor15", original["floor15"] + 1, "wrong decimal interval"),
    ("slope", "3/2", "invalid near slope"),
    ("loss", "14/5", "invalid far loss"),
    ("slope", "139/100", "insufficient tradeoff"),
    ("above", [original["above"][0]] * 3, "missing orientation"),
]:
    check({**original, key: value}, why)

for idx in range(4):
    for field in ("center", "e", "f"):
        for axis in (0, 1):
            for coefficient in (0, 1):
                for direction in (-1, 1):
                    obj = copy.deepcopy(original)
                    square = obj["base"] if idx == 0 else obj["above"][idx-1]
                    xy = square[field][axis]
                    xy[coefficient] = str(Fraction(xy[coefficient]) + Fraction(direction, 10**30))
                    check(obj, "vertex outside assigned triangle" if field == "center"
                          else "wrong edge length")
print("PASS original accepted and all corruptions rejected for the expected reasons")
