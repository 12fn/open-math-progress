#!/usr/bin/env python3
"""Exercise both checkers as subprocesses on good and damaged inputs."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

data = Path("certificate.txt").read_text(encoding="ascii").splitlines()
bad = {}
for name in ["wrong label", "missing row", "wrong triple", "wrong coordinate", "duplicate row"]:
    bad[name] = data.copy()
bad["wrong label"][16] = "+" + data[16][1:]
bad["missing row"].pop()
bad["wrong triple"][16] = data[16].replace("35B","05B")
bad["wrong coordinate"][0] = "9 5 4"
bad["duplicate row"][-1] = data[-2]

bad["boundedness"] = data.copy()
bad["boundedness"][3] = "-5 1 -3"

with TemporaryDirectory(dir=".") as d:
    path = Path(d) / "input"
    for checker in ["check.py", "direct.py"]:
        for case, lines in [("good", data), *bad.items()]:
            if case!="good" and lines==data:
                raise RuntimeError("mutation did not change input")
            path.write_text("\n".join(lines)+"\n", encoding="ascii")
            r = subprocess.run([sys.executable, checker, path], capture_output=True, text=True)
            if case=="good":
                ok = r.returncode==0 and r.stdout.startswith("PASS:")
            else:
                ok = r.returncode==1 and r.stderr.startswith("REJECT:")
            if case == "boundedness":
                detail = "origin not strictly inside normal hull" if checker == "check.py" else "singular vertex or nonpositive slack"
                ok = ok and detail in r.stderr
            if not ok:
                raise RuntimeError((checker, case, r))
            print(checker, case, (r.stdout + r.stderr).strip())
