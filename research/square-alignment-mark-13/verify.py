"""Validate the 58 witness by ordered differences and by direct translation."""
from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def compute(lines):
    require(len(lines) == 13 and all(re.fullmatch("[01]{13}", r) for r in lines), "grid")
    points = [(i, j) for i, row in enumerate(lines) for j, bit in enumerate(row) if bit == "1"]
    freq = Counter((i-k, j-l) for i, j in points for k, l in points)
    require(freq[0, 0] == len(points) and sum(freq.values()) == len(points)**2, "pair count")
    for a in range(-12, 13):
        for b in range(-12, 13):
            overlap = sum(lines[i][j] == lines[i+a][j+b] == "1"
                          for i in range(13) for j in range(13)
                          if 0 <= i+a < 13 and 0 <= j+b < 13)
            require(freq[a, b] == overlap, f"shift {(a,b)}")
    return freq


def spectrum(freq):
    return "".join(" ".join(str(freq[a, b]) for b in range(-12, 13)) + "\n"
                   for a in range(-12, 13))


def witness():
    lines = (CERT / "13.grid").read_text(encoding="ascii").splitlines()
    for doc in ("RESULT.md", "proof.md"):
        printed = (ROOT / doc).read_text().split("```text\n", 1)[1].split("```")[0]
        require(printed.splitlines() == lines, f"grid in {doc}")
    src = (ROOT / "Witness.lean").read_text().split("def mark : List Nat :=")[1].split("]")[0]
    require([r.strip() for r in src.split("[")[1].split(",")] == ["0b"+r for r in lines],
            "Lean literal")
    freq = compute(lines)
    require(spectrum(freq) == (CERT / "overlap.txt").read_text(), "overlap table")
    peak = freq.pop((0, 0))
    side = max(freq.values())
    worst = sorted(h for h in freq if freq[h] == side)
    require((peak, side, peak-side, len(worst)) == (100, 42, 58, 36), "witness")
    print("625 overlaps match. Peak 100, maximum sidelobe 42, distance 58.")
    print("Worst directions up to negation", [h for h in worst if h > (0, 0)])
    print("Maximum by absolute row shift",
          [max(freq[a,b] for b in range(-12,13)) for a in range(13)])
    return freq


if __name__ == "__main__":
    witness()
