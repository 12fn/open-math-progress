"""The inequalities of the hand proof (PROOF.md, Section 3), in exact integers, and two comparisons."""
import re

def pairs(n, J): return J * n - J * (J + 1) // 2            # pairs at most J places apart in the list
def least(M, q): return (M - q) * (M - q + 1) // 2 + q * (q + 1) // 2   # M positive integers, at most q values twice
def ends(J, span=lambda t: t - 1):                          # what the ends of the list save, spans of t elements
    return 2 * sum((J - t) * span(t + 1) for t in range(1, J))

assert ends(9) == sum(j * (j - 1) for j in range(1, 10)) == 240
for n in range(33, 20001):
    M = pairs(n, 9); s = least(M, n - 2) + 240
    assert M == 9 * n - 45 and 2 * (n - 2) <= M and 2 * s == 65 * n * n - 683 * n + 2288
    assert s > 45 * (n * (n + 1) // 2 - 1)                  # S_n, n >= 33
    if n >= 38: assert s > 45 * ((n * n + 3 * n) // 2 - 1)  # S_n with a path of at most n vertices
print("span of n elements > n(n+1)/2 - 1 for n = 33..20000, and > n(n+3)/2 - 1 for n = 38..20000")
low = lambda n, J=9, c=240: -(-(least(pairs(n, J), n - 2) + c) // (J * (J + 1) // 2))
print("n = 33: span at least", low(33), "against 560 available; without the ends", low(33, 9, 0))
print("n = 32: span at least", low(32), "against 527 available, so the hand proof stops at 33")

# n = 32 with the smallest spans of at most nine elements (found by spans.cpp)
table = {int(a): int(b) for a, b in re.findall(r"k=(\d+) span (\d+)", open("spans.out").read())}
c = ends(9, table.get)
print("n = 32 with the computed spans of 2 to 9 elements: ends save", c, "and the span is at least", low(32, 9, c))

# The counting in the kogaion project leaves out up to n pairs and uses 6 steps at n = 60. The same with J steps:
def leaves_out(n, J):
    G = pairs(n, J) - n
    return G > 0 and G * (G + 1) // 2 > J * (J + 1) // 2 * (n * (n + 1) // 2 - 1)
assert leaves_out(60, 6)
good = [n for n in range(5, 1001) if any(leaves_out(n, J) for J in range(1, 13))]
assert good == list(range(good[0], 1001))
print("the counting of the kogaion project, with the best number of steps:", good[0], "<= n <= 1000; steps at the start",
      [J for J in range(1, 13) if leaves_out(good[0], J)])
