"""Tests for the page on sums of powers under a permutation. Standard library only.

Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import math
import random
import sys
from fractions import Fraction as F
from itertools import permutations


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


E = math.exp(-1 / math.e)


def total(a, s):
    return math.fsum(math.exp(a[s[i]] * math.log(a[i])) for i in range(len(a)))


def cycles(s):
    """Lists of the cycles of s."""
    seen, out = set(), []
    for i in range(len(s)):
        if i not in seen:
            c = [i]
            while s[c[-1]] != i:
                c.append(s[c[-1]])
            seen.update(c)
            out.append(c)
    return out


def bound(s):
    lengths = [len(c) for c in cycles(s)]
    fixed = lengths.count(1)
    return len(lengths) - fixed + fixed * E


def near_total(s, d):
    """The sum for numbers close to the infimum, by the construction of the proof (cycles of length 1 to 4).
    It works with logarithms, because the numbers can be smaller than the smallest floating point number."""
    log_a = [0.0] * len(s)
    for c in cycles(s):
        r = len(c)
        if r == 1:
            log_a[c[0]] = -1.0
        elif r == 2:
            log_a[c[0]], log_a[c[1]] = math.log(d / 2), math.log(2)
        else:
            big = 2 - math.log2(d)
            log_a[c[-1]], log_a[c[-2]] = math.log(big), math.log(0.5)
            for i in range(r - 3, -1, -1):
                log_a[c[i]] = math.log(d / 2) / math.exp(log_a[c[i + 1]])
            log_a[c[0]] = min(log_a[c[0]], math.log(d / (2 * math.log(big))))
    return math.fsum(math.exp(math.exp(log_a[s[i]]) * log_a[i]) for i in range(len(s)))


def main():
    # exact upper bounds: x^(1/n) <= u is tested as u^n >= x, square roots exactly
    # (1/100, 1/2, 4)
    need(F(103, 100) ** 100 >= 4 and F(1, 10) ** 2 == F(1, 100), "roots in example 1")
    one = F(1, 10) + F(1, 2) ** 4 + F(103, 100)
    need(one == F(11925, 10000) and one < F(3, 2), "example 1")
    # (1/10000, 1/2, 10)
    need(F(10009, 10000) ** 10000 >= 10 and F(1, 100) ** 2 == F(1, 10000), "roots in example 2")
    two = F(1, 100) + F(1, 2) ** 10 + F(10009, 10000)
    need(two < F(1012, 1000) < F(3, 2), "example 2")
    cyc = (1, 2, 0)
    v = [total(a, cyc) for a in ([1e-2, .5, 4.], [1e-4, .5, 10.])]
    need(v[0] < float(one) and v[1] < float(two), "values of the examples")
    print(f"cyclic sum, m = 3: (1/100, 1/2, 4) gives {v[0]:.5f}, (1/10000, 1/2, 10) gives {v[1]:.5f}; the conjecture asks for more than 1.5")

    # the step a^b >= min(a^a, b^b)
    a, b = 1e-4, .5
    need(a ** b < min(a ** a, b ** b), "the step of the 2019 proof")
    print(f"a = 1/10000, b = 1/2: a^b = {a ** b:.4f}, a^a = {a ** a:.4f}, b^b = {b ** b:.4f}")

    # lower bound for random numbers and permutations
    random.seed(1)
    for _ in range(100000):
        m = random.randint(2, 7)
        s = list(range(m))
        random.shuffle(s)
        x = [math.exp(random.uniform(-14, 4)) for _ in range(m)]
        need(total(x, s) >= bound(s) - 1e-12, f"lower bound {s} {x}")
    print("lower bound: 100000 random cases, none below")

    # the constant is best possible, and the corollary, for all cycle types of up to 7 things without cycles longer than 4
    good = {}
    for m in range(2, 8):
        for s in permutations(range(m)):
            key = tuple(sorted((len(c) for c in cycles(s)), reverse=True))
            if key in good or max(key) > 4:
                continue
            t = near_total(s, 0.01)
            need(bound(s) - 1e-12 <= t < bound(s) + 0.01 * m + 1e-9, f"near the infimum {key}")
            good[key] = bound(s) >= m / 2
            if not good[key]:
                need(t < m / 2, f"counterexample for {key}")
    fails = [k for k in good if not good[k]]
    holds = [k for k in good if good[k] and max(k) > 2]
    need(all(good[k] for k in good if max(k) <= 2), "cycles of length at most 2")
    print("cycle types up to m = 7 with cycles of length <= 4 for which the conjecture fails:", *fails)
    print("with a cycle longer than 2 for which it holds:", *holds)
    need((3, 1, 1, 1) in holds and (3, 1, 1) in fails, "3-cycle with fixed points")

    # (2.4) where all cycles have length at most 2
    for _ in range(50000):
        x, y = (math.exp(random.uniform(-6, 2)) for _ in range(2))
        need(x ** y + y ** x >= 1 + min(x, y) ** 2 - 1e-12 and x ** x >= (1 + x * x) / 2 - 1e-12, "inequalities (2.1) and (2.2)")
    print("ALL TESTS PASSED")


main()
