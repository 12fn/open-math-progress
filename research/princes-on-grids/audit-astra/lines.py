"""Check proof steps separately from final coverage. Use both line algebra and geometry."""
from collections import Counter
import placement as p
from verify import direct, structural


def hits(point, row, col):
    value, r, c = point
    return abs(row-r) + abs(col-c) == value


def derive(d, eps, parity):
    """Symbolic cancellation of K for i=K+s. See AUDIT.md."""
    e = (d-1)//2
    if d == -1:
        yield "UL", 0
    for s in range(e, (d-e)//2+1):
        b = (parity+s) % 2
        for corner, t in (("UR", d-e-2*s-1+b), ("LR", d-e-2*s-eps-b)):
            if t >= 0:
                yield corner, t


def shells(N, n, entries):
    """List all targets for each repair and verify distance, including both ends."""
    result = Counter()
    for corner, t, o in entries:
        assert 0 <= o and 0 <= t <= 3 and o+t <= min(5, N-1)
        assert t < ((n+1)//2 if corner[0] == "U" else n//2)
        point = p.repair(N, n, (corner, t, o))
        for a in range(t+1):
            b = t-a
            row = a if corner[0] == "U" else n-1-a
            col = b if corner[1] == "L" else N-1-b
            assert hits(point, row, col)
            result[row, col] += 1
    return result


def section_five(table):
    cases = deletions = 0
    for key, entries in table.items():
        d, eps, parity = key
        losses = sorted(derive(*key))
        costs = sorted(t+o for corner, t, o in entries)
        assert losses == sorted((corner, t) for corner, t, o in entries), key
        assert len(costs) == len(set(costs)) <= 4
        assert len(set((corner, o) for corner, t, o in entries)) == len(entries)
        for k in [*range(8+parity, 130, 2), 512+parity]:
            N, n = 2*k+d, 2*k-eps
            D = N+n-2
            kept, lost = p.pattern(N, n)
            assert losses == sorted(p.missing_lines(N, n, lost))
            repairs = [p.repair(N, n, item) for item in entries]
            assert not structural(N, n, kept + repairs)
            assert all(r not in (k-1, k) for value, r, c in repairs)
            cap = 3*k + {-1: -4, 0: -1, 1: -1, 2: -1, 3: 2}[d]
            floor = 4*k + {-1: -7, 0: -6-2*eps, 1: -3, 2: -4, 3: 0}[d]
            assert max(kept)[0] <= cap < floor <= D
            assert all(value >= floor for value, r, c in repairs)
            expected = shells(N, n, entries)
            if k < 10:
                # Directly intersect *all* distance spheres of missing centers with
                # the grid. Compare with the printed corner shells, with multiplicity.
                actual = Counter((r, c) for _, _, *point in lost
                                 for r in range(n) for c in range(N) if hits(point, r, c))
                assert actual == expected, (key, actual, expected)
                # Delete repairs one at a time. Require precisely the predicted holes.
                for entry, point in zip(entries, repairs):
                    other = kept + repairs
                    other.remove(point)
                    errors, holes, _ = direct(N, n, other)
                    assert errors == {"uncovered"}
                    assert Counter(holes) == shells(N, n, [entry])
                    deletions += 1
                gap = min(repairs)[0] - max(kept)[0] if repairs else None
                print(f"d={d:2} eps={eps} K%2={parity} lost={losses} costs={costs} "
                      f"gap at K={k} is {gap}")
            cases += 1
    print(f"Table passed. Classes={len(table)} entries={sum(map(len, table.values()))} "
          f"numeric examples={cases} single deletions={deletions}")


def witness(side, h, y):
    """Pick Lemma 1's actual witness in coordinates with A=0, B=1, x=0."""
    q = h-y
    if y <= 0:
        i = q//2
        family = "A" if q%2 != side else "B"
        route = "left"
    else:
        line = h+y
        i, residue = divmod(line, 4)
        family = ("CABC", "ACCB")[side][residue]
        if family == "C":
            i = line//2 + 1
            assert i >= 1
            route = "C"
        else:
            route = "right"
            if y < i + (family == "B"):
                route = "fallback"
                i = 2*i - y + (family == "B")
                assert i == q//2 and q >= 0
    assert i >= 0
    if family == "C":
        point = (3*i, i%2, -1-i)
    elif family == "A":
        point = (3*i+1, 0, i)
    else:
        point = (3*i+2, 1, i+1)
    if route in ("left", "fallback"):
        assert y <= point[2]
    else:
        assert y >= point[2]
    assert hits(point, 1+h if side else -h, y), (side, h, y, point)
    return point, route


def plane():
    paths = Counter()
    for side in (0, 1):
        for h in range(513):
            for y in range(-512, 513):
                point, route = witness(side, h, y)
                paths[side, route] += 1
    print(f"Plane witnesses={sum(paths.values())} paths={dict(paths)}")


def trace(table):
    """Follow each selected witness through the cut, even if a second label works."""
    counts = Counter()
    for N in range(2, 61):
        for n in range(2, N+1):
            k, d, x = p.parameters(N, n)
            if d < 4 and k < 8:
                continue  # finite check, no use of Lemma 2
            assert N+1 <= 3*x+k
            kept, lost = p.pattern(N, n)
            entries = table[d, n%2, k%2] if d < 4 else []
            assert d < 4 or not lost
            inside = set(kept)
            outside = {(v, r, c) for kind, i, v, r, c in lost}
            patched = shells(N, n, entries)
            for row in range(n):
                side = int(row >= k)
                h = row-k if side else k-1-row
                for col in range(N):
                    (v, r, c), route = witness(side, h, col-x)
                    chosen = v, k-1+r, x+c
                    assert hits(chosen, row, col)
                    if chosen in inside:
                        counts["retained"] += 1
                    else:
                        assert chosen in outside and patched[row, col]
                        assert route in ("left", "C")
                        counts["replaced"] += 1
    print(f"Case I/II through N=60, designated witnesses {dict(counts)}")


if __name__ == "__main__":
    assert __debug__
    table = p.repair_table()
    section_five(table)
    plane()
    trace(table)
    print("Line checks passed.")
