"""Independent check with integer gaps and directed differences. No windows built."""
import sys
from pathlib import Path

folder = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("cert")


def reject(message):
    sys.exit("REJECT: " + message)


def verify_weights():
    w = [int(t) for t in (folder / "weights.txt").read_text().split()]
    if len(w) != 10:
        reject("wrong weight count")
    if sum(w) >= 0:
        reject("total is nonnegative")
    # Extend by reflection for clockwise gaps of 11 to 20.
    value = [0] + w + w[::-1]
    count = 0
    for a in range(1, 22):
        for b in range(a, 22):
            c = 21 - a - b
            if b <= c <= 14:
                if value[a] + value[b] + value[c] < 0:
                    reject(f"negative legal triple with gaps {a} {b} {c}")
                count += 1
    if count != 28:
        reject("unexpected gap pattern count")
    print(f"Upper OK. Weight sum {sum(w)}, all {count} sorted gap patterns pass.")


def verify_starters():
    # Each ordered pair in the starter with difference d develops onto
    # each ordered pair of difference d once. Divide by the stabilizer
    # size to count distinct blocks covering such a pair.
    cover = [0] * 21
    gaps = []
    for line in (folder / "starters.txt").read_text().splitlines():
        a, b, c = sorted(map(int, line.split()))
        if not 0 <= a < b < c < 21:
            reject("invalid starter")
        gaps.append((b-a, c-b, a+21-c))
        # A nonidentity translation fixing a triple must cycle its three
        # points, so the triple must be an equally spaced coset.
        stabilizer = 3 if gaps[-1] == (7, 7, 7) else 1
        differences = [(y-x) % 21 for x in (a,b,c) for y in (a,b,c) if y != x]
        for d in range(1, 21):
            q, r = divmod(differences.count(d), stabilizer)
            if r:
                reject("inconsistent stabilizer")
            cover[d] += q
    if cover[1:] != [1] * 20:
        reject("pair coverage by differences fails")
    if any(max(g) >= 16 for g in gaps):
        reject("bad window by largest gap")
    print(f"Lower OK. All directed differences covered once. Starter gaps {gaps}.")


if __name__ == "__main__":
    verify_weights()
    verify_starters()
