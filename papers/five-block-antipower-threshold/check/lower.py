"""The explicit words contain no five-antipower, for all k >= 14 (Proposition "lower" of the paper). Uses z3.

A word is given as a list of pieces (length, first letter, step), step 0 for a constant piece and 1 for an alternating one.
Five blocks of length b start at x. For each of the ten pairs of blocks z3 has to find a position at which they differ.
"""
from itertools import combinations, product
from lia import need
from z3 import And, Int, Or, Solver, unsat

k, m, x, b = Int("k"), Int("m"), Int("x"), Int("b")


def antipower(residue, pieces, total):
    """z3's answer to: is there a k >= 14 in the residue class for which the word has a five-antipower?"""
    ends, at = [], 0
    for length, first, step in pieces:
        ends.append((at, at + length, first, step))
        at = at + length
    s = Solver()
    s.add(k >= 14, at != total)
    need(s.check() == unsat, "length of the word")
    s = Solver()
    s.set("timeout", 900000)
    s.add(k == 10 * m + residue, k >= 14, x >= 0, b >= 3, x + 5 * b <= total)
    for i, j in combinations(range(5), 2):
        t = Int("t%d%d" % (i, j))
        s.add(0 <= t, t < b)
        letters = []
        for block in (i, j):
            p, z, h = x + block * b + t, Int("z%d%d%d" % (i, j, block)), Int("h%d%d%d" % (i, j, block))
            s.add(0 <= z, z <= 1)       # z is the letter at position p
            s.add(Or([And(lo <= p, p < hi, (2 * h + z == first + p - lo) if step else And(z == first, h == 0))
                      for lo, hi, first, step in ends]))
            letters.append(z)
        s.add(letters[0] + letters[1] == 1)
    return str(s.check())


T, U, zeros, ones = (2 * k - 2, 0, 1), (2 * k - 2, 1, 1), (2, 0, 0), (2, 1, 0)
for r in range(10):
    if r == 0:
        w = [zeros, T, zeros, T, zeros, T, (3, 0, 0)]
    elif r == 5:
        w = [(4, 0, 0), T, zeros, T, zeros, T, zeros]
    elif r % 2:
        w = [(8, 0, 0), (2 * k - 6, 0, 1), zeros, T, zeros, T, (1, 0, 0)]
    elif r == 6:
        w = [(3, 0, 0), T, ones, T, ones, T, (2, 1, 1)]
    else:
        w = [(k + 2, 0, 1), U, ones, U, (1, 1, 0), (k + 2, 1, 1)]
    need(antipower(r, w, 6 * k + 3 + (r == 5)) == "unsat", "residue %d" % r)
    print("k = %d mod 10: no five-antipower for any k >= 14" % r, flush=True)
for a in range(1, 5):
    for free in product((0, 1), repeat=3):
        loose = [(1, letter, 0) for letter in free]
        w = loose[:a - 1] + [(1, 0, 0)] + [(2 * k - 1, 0, 1), (1, 0, 0)] * 3 + loose[a - 1:]
        need(antipower(5, w, 6 * k + 4) == "unsat", (a, free))
    print("64 words, a = %d: no five-antipower for any k = 5 mod 10, k >= 15" % a, flush=True)
w = [zeros, T, zeros, T, zeros, T, (4, 0, 0)]
need(antipower(0, w, 6 * k + 4) == "sat", "control")
print("control: one more zero at the end of the word for k = 0 mod 10 gives a five-antipower, as it should")
