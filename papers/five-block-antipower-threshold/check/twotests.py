"""The two five-block tests of the paper (Lemmas "gap" and "flank"), for all sizes. Uses z3 through lia.py."""
from itertools import product
from lia import Lin, Or, Problem, need, var

y, h = Lin({"y": 1}), Lin({"h": 1})


def second_test(problem, F, g, d, T, side=()):
    """Add the regions of the parameters (F, d, T) for which some y, h satisfy the conditions of the second test."""
    half = "half%d" % len(problem.ints)                                     # floor(3F/2)
    problem.constraints += [2 * problem.z3(var(half)) <= 3 * problem.z3(F),
                            2 * problem.z3(var(half)) >= 3 * problem.z3(F) - 1]
    forms = [h - 1, y - h - 1,                      # 1 <= h < y
             d - h - 1, h + y - d - 1, T - h - y,   # h < d < h+y <= T
             F - 3 * y + h - 1,                     # 3y-h < F
             4 * y - h - F - g - 1,                 # F+g < 4y-h
             h - 4 * y + g + var(half)]             # 2(4y-h-F-g) <= F, that is 4y-h-g <= floor(3F/2)
    for s1, s2, s3 in product((1, -1), repeat=3):   # d != y, d != 4y-F-g, 3y != F+g
        differ = [s1 * (d - y) - 1, s2 * (d - 4 * y + F + g) - 1, s3 * (3 * y - F - g) - 1]
        problem.region(forms + differ, 1, eliminate=["h"], side=side)


def distance_bound(problem, F, d, T):
    """What the flank lemma says about a defect at distance d."""
    d, T, F = problem.z3(d), problem.z3(T), problem.z3(F)
    return Or(d == 1, 4 * T < F + 24, d >= F - 10, F < 70)


def main():
    F, g, d, T = var("F"), var("g"), var("d"), var("T")
    p = Problem()
    p.constraints = [p.z3(F) >= 35, p.z3(g) >= 2, 11 * p.z3(g) <= p.z3(F)]
    for s in (1, -1):
        p.region([F - 3 * y - 1, 4 * y - F - 2, F + 18 - 4 * y, y - g - 1, s * (4 * y - F - g) - 1], 1)
    need(p.covered() is None, "first test")
    print("first test: a width y exists for all F >= 35 and 2 <= g <= F/11")
    for gap in (0, 1):
        p = Problem()
        second_test(p, F, gap, d, T)
        p.constraints += [p.z3(F) >= 70, p.z3(d) >= 2, p.z3(d) < p.z3(T), p.z3(d) < p.z3(F) - 10,
                          4 * p.z3(T) >= p.z3(F) + 24]
        need(p.covered() is None, "second test")
        print("second test: g = %d, y and h exist for all F >= 70, 4T >= F+24, 2 <= d < min(T, F-10)" % gap)
    # Controls: the checker must notice when a region is missing or a hypothesis is too weak.
    p = Problem()
    p.constraints = [p.z3(F) >= 35, p.z3(g) >= 2, 11 * p.z3(g) <= p.z3(F)]
    for s in (1, -1):
        p.region([F - 3 * y - 1, 4 * y - F - 2, F + 10 - 4 * y, y - g - 1, s * (4 * y - F - g) - 1], 1)
    need(isinstance(p.covered(), dict), "control 1")
    p = Problem()
    second_test(p, F, 0, d, T)
    p.constraints += [p.z3(F) >= 56, p.z3(d) >= 2, p.z3(d) < p.z3(T), p.z3(d) < p.z3(F) - 10,
                      4 * p.z3(T) >= p.z3(F) + 24]
    need(isinstance(p.covered(), dict), "control 2")
    print("two weakened versions are rejected, as they should be")


if __name__ == "__main__":
    main()
