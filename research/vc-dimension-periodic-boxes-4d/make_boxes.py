"""Construct a box per labeling by joining *excluded* cyclic runs.
Optional regeneration, never imported by either checker.
"""
from pathlib import Path

def runs(cycle):
    # Endpoints of the retained closed arc, in units of 1/64.
    yield 0, "013f"
    yield 65535, "3f01"
    for start in range(16):
        mask = 0
        for length in range(1,16):
            mask |= 1 << cycle[(start + length - 1) % 16]
            a = 4 * ((start + length) % 16) + 1
            b = 4 * start + 1
            yield mask, f"{a:02x}{b:02x}"

def construct():
    base = list(map(int, Path("cert/order.txt").read_text().split()))
    words = {0: ""}
    for step in (0,4,8,12):
        update = {}
        for run, pair in runs([(v + step) % 16 for v in base]):
            for covered, prefix in words.items():
                union = run | covered
                if union not in update:
                    update[union] = prefix + pair
        words = update
    return "".join(words[65535 ^ m] + "\n" for m in range(65536))

if __name__ == "__main__":
    Path("cert/boxes.hex").write_text(construct())
