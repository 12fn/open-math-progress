"""The two examples of Theorem C, exact, from the definition (rounds_exact.py). Asserts every number printed in proof.md. No arguments."""
import sys
if sys.flags.optimize: sys.exit("refuses to run under python -O")
if len(sys.argv)!=1: sys.exit("usage: batch_examples.py (no arguments)")
RULE_IS_BEST = False
from fractions import Fraction as F
from rounds_exact import first
fs = frozenset
def one_bad(q): return {fs(range(len(q))) - {i}: F(x) for i, x in enumerate(q)}
def show(r):
    print({k: str(v) for k, v in r.items()}); a, b = r[(0, 1)], max(r.values())
    assert (a == b) == RULE_IS_BEST, f"rule {a} against {b}"
r = first(one_bad((1, 3, 4)), 3, F(5, 6), F(1, 3), (2, 2, 2, 2), 3); show(r)
assert r[(0, 1)] == F(1114026, 1119744) == F(185671, 186624) and r[(0, 2)] == F(1114033, 1119744) == max(r.values()) and r[(1, 2)] == F(1113014, 1119744)
r = first(one_bad((1, 3, 5)), 3, F(6, 7), F(2, 7), (2, 2, 2, 2), 3); show(r)
assert r[(0, 1)] == F(51716544, 51883209) and r[(0, 2)] == F(51717184, 51883209) == max(r.values()) and r[(1, 2)] == F(51679744, 51883209)
print("pass")
