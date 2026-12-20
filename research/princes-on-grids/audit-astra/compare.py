"""Post-audit cross-check against other supplied data, never importing supplied code."""
from json import loads
import placement as p


def compare():
    assert __debug__
    folder = p.BASE.parent
    bases = p.bases()
    js = loads((folder/"base.json").read_text())
    assert {tuple(map(int, key.split())): list(map(tuple, pts))
            for key, pts in js.items()} == bases
    print("base.json agrees with base.txt")
    skipped = set()
    for line in (folder/"none.txt").read_text().splitlines():
        flag, width, height = line.split()
        pair = int(width), int(height)
        assert flag == "NONE" and pair not in skipped
        skipped.add(pair)
    exceptions = {(2, 2), (4, 2)}
    assert skipped == set(bases) | exceptions
    print("none.txt lists the 18 unmodified recipe failures")
    table = p.repair_table()
    remaining = {(N, n) for N in range(2, 61) for n in range(2, N+1)} - exceptions
    size = len(remaining)
    with (folder/"all60.txt").open() as stream:
        for header in stream:
            N, n, count = map(int, header.split())
            remaining.remove((N, n))
            expected = bases[N, n] if (N, n) in bases else p.raw(N, n, table)
            records = [tuple(map(int, next(stream).split())) for _ in range(count)]
            assert sorted(records) == sorted(expected), (N, n)
    assert not remaining
    print(f"all60.txt exactly matches all {size} independently reconstructed placements up to order")


if __name__ == "__main__":
    compare()
