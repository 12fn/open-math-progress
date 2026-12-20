"""Black-box tests for both standalone checkers, using private temporary inputs."""
from pathlib import Path
import subprocess
import sys
import tempfile


def run_case(folder, weights, starters, reason=None):
    (folder / "weights.txt").write_text(" ".join(map(str, weights)) + "\n")
    (folder / "starters.txt").write_text("".join(
        " ".join(map(str, row)) + "\n" for row in starters))
    for script in ("check.py", "check_gaps.py"):
        p = subprocess.run([sys.executable, "-B", script, str(folder)],
                           capture_output=True, text=True, check=False)
        if reason is None:
            if p.returncode != 0:
                raise RuntimeError(f"{script} failed the control: {p.stderr}")
            print(f"{script} accepted the control")
        else:
            if p.returncode != 1 or not p.stderr.startswith("REJECT: " + reason):
                raise RuntimeError(f"{script} expected '{reason}', got {p!r}")
            print(f"{script} {p.stderr.strip()}")


def main():
    w = list(map(int, Path("cert/weights.txt").read_text().split()))
    rows = [list(map(int, line.split())) for line in
            Path("cert/starters.txt").read_text().splitlines()]
    with tempfile.TemporaryDirectory(dir=".") as name:
        tmp = Path(name)
        run_case(tmp, w, rows)
        # Increase one entry to lose strict negativity. Decrease it to
        # keep the total negative but give a legal triple negative score.
        run_case(tmp, [w[0]+1] + w[1:], rows, "total is nonnegative")
        run_case(tmp, [w[0]-1] + w[1:], rows, "negative legal triple")
        changed = [row[:] for row in rows]
        changed[1][2] += 1
        run_case(tmp, w, changed, "pair coverage")
        # Multiplication by 2 is invertible and preserves pair coverage.
        doubled = [[2*x % 21 for x in row] for row in rows]
        run_case(tmp, w, doubled, "bad window")
    print("All mutation tests passed.")


if __name__ == "__main__":
    main()
