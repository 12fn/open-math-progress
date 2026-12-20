"""Black-box tests. Each run is a fresh process, on a private copy."""
from pathlib import Path
import subprocess
import sys
import tempfile

original = Path("cert")


def run(path, failure=None):
    result = subprocess.run([sys.executable, "check.py", str(path)],
                            text=True, capture_output=True)
    if failure is None:
        if result.returncode != 0:
            raise RuntimeError(result.stderr)
        print(result.stdout.strip())
    else:
        if result.returncode == 0 or not result.stderr.rstrip().endswith("ValueError: " + failure):
            raise RuntimeError(f"expected rejection for {failure}, got {result}")
        print("Rejected as intended:", failure)


run(original)
with tempfile.TemporaryDirectory(dir=".") as tmp:
    root = Path(tmp)
    w = root / "witness.txt"
    p = root / "potential.bin"
    valid = (original / w.name).read_text()
    data = (original / p.name).read_bytes()
    p.write_bytes(data)
    # Keep a valid permutation but remove the first swap.
    xs = valid.split()
    xs[0], xs[9] = xs[9], xs[0]
    w.write_text(" ".join(xs))
    run(root, "witness fails")
    w.write_text(valid)
    p.write_bytes(data[:-1] + bytes([52]))
    run(root, "bad labels")
    changed = bytearray(data)
    changed[65536] = 0
    p.write_bytes(changed)
    run(root, "edge fails from 0 to 65536")
