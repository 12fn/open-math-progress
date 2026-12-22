"""Optional search over all repeated orders by bit-mask transitions."""
from fractions import Fraction
from itertools import permutations

def cost(word):
    seen = {}
    mask = clock = steps = 0
    while mask not in seen:
        seen[mask] = clock, steps
        for k in word:
            tail = mask & -(1 << k)
            filled = (mask ^ (tail & -tail)) | (1 << k)
            clock += filled & 1
            mask = filled >> 1
        steps += 1
    c, n = seen[mask]
    return Fraction(clock-c, steps-n)

for m in range(2, 10):
    hist = {}
    for order in permutations(range(m)):
        v = cost(order)
        hist[v] = hist.get(v, 0) + 1
    print(m, max(hist), hist[max(hist)], flush=True)
