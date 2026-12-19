"""Run the standalone replay as a separate process on genuine and altered data."""
import gzip
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ORIGINAL = ROOT / "certificates"


def replay(folder, expected=None):
    run = subprocess.run([sys.executable, str(ROOT / "checks/checker.py"), str(folder)],
                         capture_output=True, text=True)
    if expected is None:
        if run.returncode or not run.stdout.startswith("ACCEPT "):
            raise RuntimeError(run.stderr or run.stdout)
        print(run.stdout.strip(), flush=True)
    else:
        if run.returncode != 1 or not run.stderr.startswith("REJECT " + expected):
            raise RuntimeError(f"Expected rejection for {expected!r}, got {run!r}")
        print("expected", run.stderr.strip(), flush=True)


def change(data, old, new):
    if data.count(old) != 1:
        raise ValueError(f"mutation target must be unique: {old!r}")
    return data.replace(old, new)


def main():
    replay(ORIGINAL)
    rows = gzip.decompress((ORIGINAL / "passes.tsv.gz").read_bytes())
    counts = (ORIGINAL / "counts.tsv").read_bytes()
    with tempfile.TemporaryDirectory(dir=ROOT) as name:
        tmp = Path(name)
        table = tmp / "counts.tsv"
        passes = tmp / "passes.tsv.gz"
        table.write_bytes(counts)
        for old, new, reason in [
            (b"\n221\t0111\t", b"\n221\t1111\t", "decision"),
            (b"\n231\t0000\t213\t", b"\n231\t0000\t312\t", "pass output"),
            (b"\n21\t111\t12\t12\t12\n", b"\n", "word or row shape"),
        ]:
            passes.write_bytes(gzip.compress(change(rows, old, new), compresslevel=1))
            replay(tmp, reason)
        passes.write_bytes((ORIGINAL / "passes.tsv.gz").read_bytes())
        table.write_bytes(change(counts, b"\n3\t1\t13\t11\n", b"\n3\t1\t13\t12\n"))
        replay(tmp, "count")


if __name__ == "__main__":
    main()
