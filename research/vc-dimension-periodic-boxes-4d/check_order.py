"""Check the short certificate directly, using only integer comparisons."""
import sys
from pathlib import Path

def require(test, message):
    if not test:
        raise ValueError(message)

def verify(path):
    order = list(map(int, Path(path).read_text().split()))
    require(sorted(order) == list(range(16)), "not a permutation")
    # Units 1/64.  Rank r has coordinate 4r+2, cuts occur at 4k+1.
    reached = {65535}
    counts = []
    for j in range(4):
        x = [4 * order.index((i - 4*j) % 16) + 2 for i in range(16)]
        cuts = list(range(1, 64, 4)) + [63]
        traces = set()
        for a in cuts:
            for b in cuts:
                if a == b:
                    continue
                tr = sum(1 << i for i, v in enumerate(x)
                         if (a <= v <= b if a < b else v >= a or v <= b))
                traces.add(tr)
        reached = {p & q for p in reached for q in traces}
        counts.append(len(reached))
    require(reached == set(range(65536)), f"incomplete coverage: {counts}")
    require(counts == [242, 5598, 38506, 65536], "changed intermediate counts")
    print("PASS, box trace counts:", *counts)

if __name__ == '__main__':
    verify(sys.argv[1] if len(sys.argv) > 1 else "cert/order.txt")
