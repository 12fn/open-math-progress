#!/usr/bin/env python3
"""Use each verifier as a black box. Work on copies inside this directory."""
from pathlib import Path
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
original = root/"certificates/rows.csv"
lines = original.read_text(encoding="ascii").splitlines()


def invoke(program, path):
    return run([executable, "-I", "-B", str(root/program), str(path)],
               text=True, capture_output=True, timeout=15)


with TemporaryDirectory(dir=root) as folder:
    scratch = Path(folder)/"corrupted.csv"
    for program in ("check.py", "paper_check.py"):
        control = invoke(program, original)
        if control.returncode != 0 or "PASS all nine tuples" not in control.stdout:
            raise SystemExit(f"{program} failed on original: {control.stderr}")
        failures = 0

        def reject(rows, reason):
            scratch.write_text("\n".join(rows)+"\n", encoding="ascii")
            result = invoke(program, scratch)
            if (result.returncode != 1 or not result.stderr.startswith("REJECT ")
                    or reason not in result.stderr):
                raise SystemExit(f"{program}: expected rejection ({reason}): {result}")

        for i in range(1, 10):
            vals = list(map(int, lines[i].split(",")))
            # A different constant coefficient, the opposite sign and a wrong shift.
            for col, value, why in [(12,(vals[12]+1)%5,"extraction"),
                                    (5,-vals[5],"support"), (8,vals[8]+1,"shift")]:
                changed, bad = vals.copy(), lines.copy()
                changed[col] = value
                bad[i] = ",".join(map(str, changed))
                reject(bad, f"row {i} {why}")
                failures += 1
        reject(lines[:-1], "")
        reject(lines[:-1]+[lines[1]], "")
        print(f"{program}: original accepted, {failures+2} corruptions rejected")
