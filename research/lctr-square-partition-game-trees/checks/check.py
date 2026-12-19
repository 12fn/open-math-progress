"""Check the entire CSV by independent integer optimization. Standard library only."""
from pathlib import Path
import sys

LIMIT = 13
HEADER = "n,downright,lctr,downright_winners,lctr_winners"


def optimize(empty):
    """Process permitted widths in descending order. Count ties exactly."""
    cap = LIMIT**2
    # Grid of rectangle tree sizes by first move. Zero dimensions stand
    # for an absent child (Downright) or one terminal node (LCTR).
    grid = [[empty] * (cap + 1) for _ in range(cap + 1)]
    for r in range(1, cap + 1):
        for w in range(1, cap + 1):
            grid[r][w] = 1 + grid[r - 1][w] + grid[r][w - 1]

    # dp[a][r] = (best nodes, number of maximizers) for area a, r rows.
    dp = [{} for _ in range(cap + 1)]
    dp[0][0] = (empty, 1)
    for w in range(cap, 0, -1):
        for a in range(cap - w + 1):
            target = dp[a + w]
            for r, (value, ways) in dp[a].items():
                # Appending this row adds the same nodes as it adds
                # below a rectangle, since every cell above it is present.
                candidate = value + grid[r + 1][w] - grid[r][w]
                best, count = target.get(r + 1, (-1, 0))
                if candidate > best:
                    target[r + 1] = (candidate, ways)
                elif candidate == best:
                    target[r + 1] = (best, count + ways)
    for n in range(1, LIMIT + 1):
        options = dp[n*n].values()
        best = max(v for v, _ in options)
        winners = sum(c for v, c in options if v == best)
        if best != grid[n][n]:
            raise ArithmeticError(f"square loses at n={n}, empty={empty}")
        yield best, winners


def verify(path):
    lines = path.read_text(encoding="ascii").splitlines()
    if len(lines) != LIMIT + 1 or lines[0] != HEADER:
        raise ValueError("bad header or incomplete coverage")
    for n, ((d, dc), (l, lc)) in enumerate(zip(optimize(0), optimize(1)), 1):
        expected = f"{n},{d},{l},{dc},{lc}"
        if lines[n] != expected:
            raise ValueError(f"n={n}: expected {expected}, received {lines[n]}")


if __name__ == "__main__":
    try:
        verify(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("maxima.csv"))
    except (ValueError, OSError) as exc:
        sys.exit(f"REJECT {exc}")
    print(f"PASS both games, square scores, maxima and counts of maximizers for n=1..{LIMIT}")
