"""Verify the literal recipe, then the full construction, over the requested range."""
from collections import Counter
from hashlib import sha256
import re

import placement as p
from verify import direct, by_row


def test():
    assert __debug__
    for file in (p.PROOF, p.BASE):
        print(file.name, sha256(file.read_bytes()).hexdigest())
    table, bases = p.repair_table(), p.bases()
    finite = p.PROOF.read_text(encoding="utf-8").split("## 6.")[1].split("∈")[1].split("}")[0]
    listed = {(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", finite)}
    impossible = {(2, 2), (4, 2)}
    assert len(listed) == 18 and listed == set(bases) | impossible
    for (N, n), points in bases.items():
        errors, holes, minimum = direct(N, n, points)
        assert not errors, (N, n, errors, holes)
        print(f"BASE {N} {n} labels={len(points)} max={max(points)[0]} D={N+n-2} min_hits={minimum}")
    raw_errors = set()
    counts = Counter()
    for N in range(2, 61):
        for n in range(2, N+1):
            k, d, _ = p.parameters(N, n)
            category = "I" if d >= 4 else "II" if k >= 8 else "finite"
            counts[category] += 1
            points = p.raw(N, n, table)
            errors, holes, minimum = direct(N, n, points)
            if errors:
                raw_errors.add((N, n))
                print(f"RAW FAIL {N} {n} {sorted(errors)} holes={holes[:5]}")
            if (N, n) in impossible:
                assert errors
                continue
            if (N, n) in bases:
                points = bases[N, n]  # checked directly above
            else:
                assert not errors and minimum >= 1, (N, n, errors, holes)
            by_row(N, n, points)
            counts["valid"] += 1
            counts["targets"] += N*n
            counts["boundary"] += 2*(N+n)-4
            counts["labelled"] += len(points)
    assert raw_errors == listed
    assert counts["valid"] == 1768
    print("Through N=60", dict(counts), "raw failures", len(raw_errors))
    # Every near-square parity class, both sides of the d=4 transition,
    # and some larger square, rectangular and thin grids.
    sizes = [(2*k+d, 2*k-b) for k in (512, 513) for b in (0, 1)
             for d in range(-b, 6)]
    sizes += [(4096, 4096), (4095, 4095), (8193, 4097), (5003, 1001),
              (65535, 17), (100000, 3), (100003, 2)]
    assert len(set(sizes)) == len(sizes)
    for N, n in sizes:
        points = p.raw(N, n, table)
        by_row(N, n, points)
        print(f"LARGE PASS {N} {n} labels={len(points)} max={max(points)[0]} D={N+n-2}")
    print(f"Large sizes={len(sizes)} targets={sum(N*n for N, n in sizes)}")
    print("Construction checks passed.")


if __name__ == "__main__":
    test()
