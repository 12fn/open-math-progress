"""Direct checker. Use only the Python standard library, exact integers and sets."""
from itertools import combinations
from pathlib import Path
import sys

N = 21
points = range(N)


def windows(k):
    circle = list(points) * 2
    return [set(circle[s:s+k]) for s in points]


def upper(path):
    weights = list(map(int, path.read_text().split()))
    if len(weights) != 10:
        raise ValueError("expected ten weights")

    def weight(i, j):
        return weights[min(abs(i-j), N-abs(i-j)) - 1]

    total = sum(weight(i, j) for i, j in combinations(points, 2))
    if total >= 0:
        raise ValueError(f"total is nonnegative ({total})")

    forbidden = windows(7)
    scores = []
    for triple in combinations(points, 3):
        if any(window.issuperset(triple) for window in forbidden):
            continue
        score = sum(weight(i, j) for i, j in combinations(triple, 2))
        if score < 0:
            raise ValueError(f"negative legal triple {triple} ({score})")
        scores.append(score)
    if len(scores) != 1015:
        raise ValueError("unexpected legal triple count")
    print(f"Upper OK. Pair total {total}, {len(scores)} legal triples, minimum {min(scores)}.")


def lower(path):
    blocks = set()
    for line in path.read_text().splitlines():
        row = list(map(int, line.split()))
        if len(row) != 3 or len(set(row)) != 3 or not set(row) <= set(points):
            raise ValueError(f"invalid starter {row}")
        for i in points:
            blocks.add(tuple(sorted((x+i) % N for x in row)))

    for pair in combinations(points, 2):
        multiplicity = sum(set(pair).issubset(b) for b in blocks)
        if multiplicity != 1:
            raise ValueError(f"pair coverage {pair} is {multiplicity}")
    if len(blocks) != 70:
        raise ValueError("incorrect block count")

    for s, window in enumerate(windows(6)):
        for b in sorted(blocks):
            if window.issuperset(b):
                raise ValueError(f"bad window starting at {s} contains {b}")
    print(f"Lower OK. {len(blocks)} blocks, each pair once, all {N} six-windows clear.")


if __name__ == "__main__":
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("cert")
    try:
        upper(root / "weights.txt")
        lower(root / "starters.txt")
    except ValueError as exc:
        sys.exit(f"REJECT: {exc}")
