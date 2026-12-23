"""Exact tests of equal-sites.md: as many sites as detectors (N=M) and perfect detection (P_D=1).
Not part of the proof, which is on paper.  Integer arithmetic only, standard library only, no code shared with the other programs.
  A  value of every placement for M<=8 from the definition of the model, by listing the alarm counts at all N sites,
     compared with the closed forms used in the proof (N=M and N=M+1)
  B  the three statements of Proposition 1 for M<=16, by listing all placements, ties included
  C  the steps of the proof: the difference q(1-q^(M-1)), the monotone function H, and tails 1^(M-2)
  D  the discounted recursion, by listing all placements (a test; the proof is in discounts-and-large-numbers.md, Corollary 2)
usage: check_equal_sites.py            all four parts
       check_equal_sites.py --plant    four altered statements; every one must be caught (exit status 0 if so)"""
import sys
from math import comb, gcd

def placements(total, cap):
    """partitions of total into parts <= cap, largest part first"""
    if total == 0:
        return [[]]
    return [[k] + rest for k in range(min(total, cap), 0, -1) for rest in placements(total - k, k)]

def by_definition(v, sites, a, b):
    """b^M * sum over readings of max_i P(readings | source at i), for P_F=a/b, P_D=1"""
    size = v + [0] * (sites - len(v))
    states = [(1, [])]
    for s in size:                      # alarm counts site by site, with the number of readings that give them
        states = [(w * comb(s, c), cs + [c]) for w, cs in states for c in range(s + 1)]
    total = 0
    for w, cs in states:
        best = 0
        for i, s in enumerate(size):    # source at site i: all its detectors must fire (P_D=1)
            if cs[i] < s:
                continue
            p = b ** s                  # common denominator b^M
            for j, t in enumerate(size):
                if j != i:
                    p *= a ** cs[j] * (b - a) ** (t - cs[j])
            best = max(best, p)
        total += w * best
    return total

def closed(v, sites, a, b):
    """the closed form of proof.md (6.1), times b^M; without an empty site the last term is missing"""
    M, total, run, used = sum(v), 0, 1, 0
    for s in [0] + v:
        run *= (b ** s - a ** s) if s else 1
        used += s
        total += run * b ** (M - used)
    return total if sites > len(v) else total - run

def dominates(x, y):
    p = q = 0
    for i in range(max(len(x), len(y))):
        p += x[i] if i < len(x) else 0
        q += y[i] if i < len(y) else 0
        if p < q:
            return False
    return True

def optima(P, sites, a, b):
    val = [closed(v, sites, a, b) for v in P]
    top = max(val)
    return [v for v, x in zip(P, val) if x == top]

FRACTIONS = sorted({(a // gcd(a, b), b // gcd(a, b)) for b in (24, 35, 37) for a in range(1, b)}, key=lambda t: t[0] / t[1])

def part_a():
    n = 0
    for M in range(1, 9):
        for a, b in ((1, 7), (2, 5), (3, 4)):
            for v in placements(M, M):
                for sites in (M, M + 1):
                    assert by_definition(v, sites, a, b) == closed(v, sites, a, b), (v, sites, a, b)
                    n += 1
    print(f"A. closed form = definition of the model: {n} exact cases, M = 1..8, N = M and M+1")

def part_b(last=lambda M: [2] + [1] * (M - 2), first_ok=False, order=dominates, top=16):
    n = switched = 0
    for M in range(2, top + 1):
        P, ones, before = placements(M, M), [1] * M, None
        for a, b in FRACTIONS:
            wide, tight = optima(P, M + 1, a, b), optima(P, M, a, b)
            if ones in wide and not first_ok:
                assert tight == [last(M)], ("replacement", M, a, b, tight)
                switched += 1
            else:
                assert tight == wide, ("same optima", M, a, b, tight, wide)
            assert before is None or all(order(x, y) for x in tight for y in before), ("order", M, a, b)
            before = tight
            n += 1
    print(f"B. Proposition 1: {n} exact pairs (M, P_F), M = 2..{top}; 1^M replaced in {switched} of them")

def part_c(shift=0):
    n = 0
    for M in range(2, 41):
        for a, b in FRACTIONS:
            q = b - a
            two, one = closed([2] + [1] * (M - 2), M, a, b), closed([1] * M, M, a, b)
            assert (two - one) * b ** shift == q * (b ** (M - 1) - q ** (M - 1)), ("difference", M, a, b)
            # exp H(c) = (1-f^c)(1-q^(M-c+1)), times b^(M+1)
            H = [None] + [(b ** c - a ** c) * (b ** (M - c + 1) - q ** (M - c + 1)) for c in range(1, M + 1)]
            if H[1] >= H[2]:
                assert all(H[c] > H[c + 1] for c in range(2, M)), ("H", M, a, b)
                n += 1
    print(f"C. steps of the proof: 39 x {len(FRACTIONS)} differences exact; H decreasing from c = 2 in all {n} cases with H(1) >= H(2)")

def part_d():
    n = 0
    for bn, bd in ((1, 10), (1, 2), (9, 10), (3, 2), (5, 1)):
        for M in range(1, 13):
            P, before = placements(M, M), None
            for a, b in FRACTIONS:
                val = []
                for v in P:             # 1 + beta(1-f^v1)(1 + beta(1-f^v2)(...)), scaled by (bd b^M)^M
                    x = one = 1
                    for s in reversed(v):
                        one *= bd * b ** s
                        x = one + bn * (b ** s - a ** s) * x
                    val.append(x * (bd ** (M - len(v))))
                best = max(val)
                now = [v for v, x in zip(P, val) if x == best]
                assert before is None or all(dominates(x, y) for x in now for y in before), ("discount", bn, bd, M, a, b)
                before = now
                n += 1
    print(f"D. discounted recursion (a test of Corollary 2 in discounts-and-large-numbers.md): ordered in {n} exact cases, 5 discounts, M = 1..12")

def plant():
    tests = {"1^M kept as an optimum for N=M": lambda: part_b(first_ok=True, top=6),
             "(2,2,1,..) in place of (2,1,..)": lambda: part_b(last=lambda M: [2, 2] + [1] * (M - 4) if M > 3 else [2] + [1] * (M - 2), top=6),
             "order reversed": lambda: part_b(order=lambda x, y: dominates(y, x), top=6),
             "difference off by a factor": lambda: part_c(shift=1)}
    for name, run in tests.items():
        try:
            run()
        except AssertionError as e:
            print("caught:", name, e.args[0])
        else:
            print("NOT CAUGHT:", name)
            sys.exit(1)
    print("all 4 altered statements caught")

if __name__ == "__main__":
    if sys.argv[1:] == ["--plant"]:
        plant()
    else:
        part_a(); part_b(); part_c(); part_d()
        print("ALL PASSED")
