"""Certify complete small curves using the model, with symmetry reduction.

Enumerate requests by adding an incomparable error at each step. This is
the include/exclude recurrence in breadth-first order, merging images.
"""
from recurrence import Model, bitset, bits, evaluate, solve
from math import inf
import json


def swaps(model):
    """Adjacent transpositions of same-class points, on family bitsets."""
    for i in range(model.m-1):
        if i+1 == model.p:
            continue
        lo = bitset(a for a in bits(model.universe) if (a >> i) & 3 == 1)
        yield lo, 1 << i


def orbit(family, generators):
    seen = {family}
    queue = [family]
    for f in queue:
        for lo, d in generators:
            moved = lo & (f ^ (f >> d))
            g = f ^ moved ^ (moved << d)
            if g not in seen:
                seen.add(g)
                queue.append(g)
    return seen


def scan(m, p):
    model = Model(m, p)
    generators = list(swaps(model))
    layer = [0]
    reps, all_requests = 0, 0
    best = {}
    while layer:
        pending = set()
        for parent in layer:
            allowed = model.universe
            for a in bits(parent):
                allowed &= model.inc[a]
            for a in bits(allowed):
                pending.add(parent | (1 << a))
        layer = []
        while pending:
            f = next(iter(pending))
            images = orbit(f, generators)
            pending.difference_update(images)
            reps += 1
            all_requests += len(images)
            family = list(bits(f))
            cost, orders = model.minimum(family)
            if cost == inf:
                continue
            # Supersets of impossible requests cannot work. Otherwise extend.
            layer.append(f)
            q = len(family)
            if cost not in best or q > best[cost][0]:
                best[cost] = (q, p, orders)
    print(f"m={m} p={p}   tested {reps} orbits ({all_requests} requests)")
    return best


def run():
    expected = {
        2: [1],
        3: [2],
        4: [3, 4],
        5: [4, 7, 9],
        6: [5, 9, 11, 12, 13, 13, 14, 14, 15],
    }
    witness = {}
    for m, row in expected.items():
        scans = [scan(m, p) for p in range(1, m//2+1)]
        if m == 6:
            class_curves = [[max(v[0] for cost, v in tab.items() if cost <= d)
                             for d in range(1, 10)] for tab in scans]
            print("m=6 fixed positive counts 1, 2, 3", class_curves)
            assert class_curves[1][6] == 14 and class_curves[2][6] == 13
        series = []
        witness[m] = {}
        for d, target in enumerate(row, 1):
            q, p, orders = max(v for scan_result in scans
                               for c, v in scan_result.items() if c <= d)
            f = evaluate(m, p, orders)
            assert len(f) == q == target and len(orders) <= d
            # Check exact-output mode, also for witnesses found in inclusion mode.
            exact, data = Model(m, p).minimum(f, exact=True)
            assert exact <= len(orders) and evaluate(m, p, data) == f
            if m <= 5:
                assert solve(m, d)[0] == target
            series.append(q)
            witness[m][d] = [q, p, orders]
        assert max(v[0] for row_data in scans for v in row_data.values()) == row[-1]
        print("curve", m, *series)
    print("All curves agree.")
    return witness


if __name__ == "__main__":
    import sys
    data = run()
    if "--save" in sys.argv:
        with open("small.json", "w") as out:
            json.dump(data, out)
            out.write("\n")

