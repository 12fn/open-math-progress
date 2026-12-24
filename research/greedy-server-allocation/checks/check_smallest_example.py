"""The example of the README, from the balance equations alone: 3 jobs, 3 stations, workloads 55, 56, 152, 6 machines.
Jobs go round the stations 1 -> 2 -> 3 -> 1; station i with n jobs and c machines finishes work at rate min(n,c)/workload.
For each allocation the 10 balance equations are solved in exact fractions; no formula for the throughput is used.
The numbers printed on the page are in PATH, BETTER and LOSS and are compared with the solution."""
import sys
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")

JOBS, LOAD, MACHINES = 3, (55, 56, 152), 6
# the rule's path: allocation, throughput
PATH = [((1, 1, 1), F(49217, 8164855)), ((1, 1, 2), F(37665, 4248727)),
        ((1, 1, 3), F(112995, 11868229)), ((1, 2, 3), F(108291, 10499365))]
BETTER = ((2, 2, 2), F(138338, 13412231))
LOSS = F(37248149, 1452461155370)                  # 0.0026 %
# the table of all allocations of six machines, in units of 1/100000 jobs per unit of time
TABLE = {(1, 1, 4): "952.080", (1, 2, 3): "1031.405", (1, 3, 2): "955.502", (1, 4, 1): "619.306", (2, 1, 3): "1028.025",
         (2, 2, 2): "1031.432", (2, 3, 1): "635.966", (3, 1, 2): "952.514", (3, 2, 1): "635.899", (4, 1, 1): "618.606"}

def states(n, parts):
    if parts == 1: return [(n,)]
    return [(k,) + r for k in range(n + 1) for r in states(n - k, parts - 1)]

def solve(rows):
    """Gauss-Jordan elimination for a square system; each row ends with its right-hand side."""
    n = len(rows)
    for col in range(n):
        piv = next(r for r in range(col, n) if rows[r][col] != 0)
        rows[col], rows[piv] = rows[piv], rows[col]
        rows[col] = [x / rows[col][col] for x in rows[col]]
        for r in range(n):
            if r != col and rows[r][col] != 0:
                m = rows[r][col]; rows[r] = [x - m * y for x, y in zip(rows[r], rows[col])]
    return [row[-1] for row in rows]

def throughput(c, LOAD=LOAD):
    st = states(JOBS, 3); where = {s: i for i, s in enumerate(st)}
    rate = lambda s, i: F(min(s[i], c[i]), LOAD[i])
    eq = [[F(0)] * (len(st) + 1) for _ in st]
    for s in st:
        for i in range(3):
            if s[i]:
                t = list(s); t[i] -= 1; t[(i + 1) % 3] += 1
                eq[where[tuple(t)]][where[s]] += rate(s, i)      # flow into the next state
                eq[where[s]][where[s]] -= rate(s, i)             # flow out of this state
    full = [r[:] for r in eq]
    eq[-1] = [F(1)] * (len(st) + 1)                              # probabilities add up to 1
    p = solve(eq)
    assert len(p) == 10 and all(x > 0 for x in p) and sum(p) == 1
    assert all(sum(a * x for a, x in zip(row, p)) == 0 for row in full), "balance equations"
    flow = [sum(x * rate(s, i) for x, s in zip(p, st)) for i in range(3)]
    assert flow[0] == flow[1] == flow[2]
    return flow[0]

def path_of_the_rule(LOAD=LOAD):
    c = (1, 1, 1); path = [(c, throughput(c, LOAD))]; steps = []
    while sum(c) < MACHINES:
        opt = {tuple(x + (i == j) for j, x in enumerate(c)): None for i in range(3)}
        for a in opt: opt[a] = throughput(a, LOAD)
        c = max(opt, key=opt.get)
        assert all(v < opt[c] for a, v in opt.items() if a != c), "the best station is not unique"
        steps.append(opt); path.append((c, opt[c]))
    return path, steps

def everything(total, LOAD=LOAD):
    return {(x, y, total - x - y): throughput((x, y, total - x - y), LOAD) for x in range(1, total - 1) for y in range(1, total - x)}

if __name__ == "__main__":
    path, steps = path_of_the_rule()
    assert path == PATH, "the path of the rule"
    assert len(steps) == 3 and all(len(o) == 3 for o in steps), "number of steps"
    close = 1 - steps[1][1, 2, 2] / steps[1][1, 1, 3]        # the close call at five machines
    assert "%.3f" % (100 * close) == "0.028", "the close call"
    for a, v in path: print("the rule:", a, "throughput", v, "= %.8f" % v)
    for total, count in ((4, 3), (5, 6)):                    # up to five machines the rule is still best
        e = everything(total); assert len(e) == count and max(e.values()) == dict(path)[path[total - 3][0]], "best with fewer machines"
    e = everything(MACHINES)
    assert len(e) == 10 and {a: "%.3f" % (v * 100000) for a, v in e.items()} == TABLE, "table of allocations"
    best, value = BETTER
    assert e[best] == value and all(v < value for a, v in e.items() if a != best), "the better allocation"
    assert 1 - path[-1][1] / value == LOSS and "%.4f" % (100 * LOSS) == "0.0026", "the loss"
    print("better:  ", best, "throughput", value, "= %.8f" % value, "- the best of all 10 allocations of 6 machines")
    print("loss of the rule:", LOSS, "= %.5f %%" % (100 * LOSS))
    # the same sizes and the same allocations with a loss a hundred times larger
    load = (1100, 1101, 3000); path, steps = path_of_the_rule(load); e = everything(MACHINES, load); top = max(e, key=e.get)
    assert [a for a, v in path] == [a for a, v in PATH] and top == (2, 2, 2) and len(steps) == 3, "the second workloads"
    assert "%.3f" % (100 * (1 - path[-1][1] / e[top])) == "0.257", "the second loss"
    print("workloads", load, ": the same path, the same best allocation, loss 0.257 %")
    print("CHECK PASSED")
