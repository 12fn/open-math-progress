"""Print the size 64 joint certificate as tab-separated values."""

import signed

if __name__ == "__main__":
    _, _, _, counts = next(signed.series(64, joint=True))
    print("odd", "r1", "r2", "count", sep="\t")
    for key in sorted(counts):
        print(*key, counts[key], sep="\t")
