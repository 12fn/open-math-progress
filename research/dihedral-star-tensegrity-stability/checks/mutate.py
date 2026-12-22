"""Black-box test of the standalone verifier, with no verifier or generator imports."""
import json
import subprocess
import sys
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

folder = Path(__file__).resolve().parent
data = json.loads((folder / "bounds.json").read_text())


def mutations():
    for n, (roots, limits) in data.items():
        for j in range(len(roots)):
            d = deepcopy(data)
            d[n][0][j] += 100
            yield d
        for v in limits:
            d = deepcopy(data)
            d[n][1][v] += 1
            yield d
            d = deepcopy(data)
            d[n][1][v] -= 1
            yield d
    d = deepcopy(data)
    del d["7"][1]["2"]
    yield d
    d = deepcopy(data)
    d["7"][0].reverse()
    yield d


with TemporaryDirectory() as tmp:
    path = Path(tmp)/"test.json"
    def run(d):
        path.write_text(json.dumps(d))
        return subprocess.run([sys.executable, "-B", str(folder/"check.py"), str(path)],
                              capture_output=True, text=True)
    good = run(data)
    if good.returncode:
        sys.exit("original did not pass: " + good.stderr)
    for count,d in enumerate(mutations(),1):
        p = run(d)
        if p.returncode != 1 or not p.stderr.startswith("REJECTED "):
            sys.exit(f"mutation {count} did not trigger an explicit rejection: {p}")
    print(f"original accepted, all {count} corruptions rejected")
