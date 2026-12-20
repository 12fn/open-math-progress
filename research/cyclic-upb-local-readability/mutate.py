"""Exercise the actual CLI on changed files, also under optimized Python."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def run(n, p, failure=None):
    r = subprocess.run([sys.executable, "-I", "-O", "check.py", str(n), str(p)],
                       capture_output=True, text=True)
    if failure is None:
        if r.returncode:
            raise RuntimeError(r.stderr)
    elif r.returncode != 1 or not r.stderr.rstrip().endswith("ValueError: "+failure):
        raise RuntimeError((failure, r.returncode, r.stdout, r.stderr))


with tempfile.TemporaryDirectory(dir=".") as tmp:
    bad = Path(tmp) / "bad.json"
    for n in [5,7]:
        cert = Path(f"certificates/K{n+1}.json")
        run(n, cert)
        orig = json.loads(cert.read_text())
        for error in ["vertices", "edge color", "ordered pair",
                      "missing ordered pairs", "order", "word"]:
            data = deepcopy(orig)
            cycles = data["cycles"]
            w = cycles[-1][2]
            if error == "vertices":
                w[1] = w[2]
            elif error == "edge color":
                w[1],w[2] = w[2],w[1]
            elif error == "ordered pair":
                cycles[-1] = cycles[0]
            elif error == "missing ordered pairs":
                cycles.pop()
            elif error == "order":
                data["order"] += 2
            else:
                w[2] = False
            bad.write_text(json.dumps(data))
            run(n, bad, error)
            print(f"K{n+1} mutation rejected ({error})")


def boundary(file, failure=None):
    r = subprocess.run([sys.executable, "-I", "-O", "check_boundary.py", str(file)],
                       capture_output=True, text=True)
    if failure is None:
        if r.returncode:
            raise RuntimeError(r.stderr)
    elif r.returncode != 1 or not r.stderr.rstrip().endswith("ValueError: "+failure):
        raise RuntimeError((failure, r.returncode, r.stdout, r.stderr))


with tempfile.TemporaryDirectory(dir=".") as tmp:
    bad = Path(tmp) / "bad.json"
    cert = Path("certificates/boundary.json")
    boundary(cert)
    data = json.loads(cert.read_text())
    # Rotate one ray, then both endpoints of a paired frame. The last
    # mutation preserves the matching, so the matrix test must catch it.
    for r, error in [(0,"wrong factorization"),(4,"nonzero commutator")]:
        x,y = data[r][3]
        data[r][3] = [101*x-y,x+101*y]
        bad.write_text(json.dumps(data))
        boundary(bad, error)
        print(f"Noncyclic K8 mutation rejected ({error})")
