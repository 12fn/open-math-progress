"""Replay the standalone verifier on corrupt, well-shaped integer input."""

import json, subprocess, sys, tempfile
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")


def run(name):
    return subprocess.run(
        [sys.executable, "check.py", str(name)], capture_output=True, text=True
    )


original = Path("cert.json")
good = run(original)
assert good.returncode == 0, good.stderr
print(good.stdout.strip())
with tempfile.TemporaryDirectory(dir=".") as d:
    path = Path(d) / "bad.json"
    for s, i, k, j, delta in [
        (0, 0, 0, 0, 10**15),
        (0, 68, 8, 1, -(10**16)),
        (1, 42, 5, 0, 10**16),
    ]:
        data = json.loads(original.read_text())
        data[s][i][k][j] += delta
        path.write_text(json.dumps(data))
        r = run(path)
        assert (
            r.returncode and "AssertionError:" in r.stderr and "in validate" in r.stderr
        ), r.stderr
        print("Correctly rejected change at", s, i, k, j)
