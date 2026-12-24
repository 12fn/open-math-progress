"""The worked example of README.md: 14 tickets, good machines always win, bad ones never, two plays, one win wanted.
Prints and asserts every number used there. Imported by picture.py. No arguments."""
import sys, itertools
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from fractions import Fraction as F
TICKETS = {(): 1, (1,): 1, (2,): 2, (3,): 2, (1, 2): 3, (1, 3): 3, (2, 3): 1, (1, 2, 3): 1}
RULE, BEST = F(11, 14), F(12, 14)
total = sum(TICKETS.values())
def products(W): return {i: W[(i,)]*W[tuple(j for j in (1, 2, 3) if j != i)] for i in (1, 2, 3)}
def test(W): a = sorted(products(W).values()); return a[0] == a[1]                 # condition (M)
def left(lost): return {K: w for K, w in TICKETS.items() if not set(lost) & set(K)}  # tickets that remain after losses on these machines
def good(lost): return {i: sum(w for K, w in left(lost).items() if i in K) for i in (1, 2, 3)}
def plan(first):                       # best second machine after a loss, and the number of winning tickets of the plan
    g = good((first,)); top = max(g.values()); return [i for i in g if g[i] == top], good(())[first] + top
def likeliest(): g = good(()); return [i for i in g if g[i] == max(g.values())]
if __name__ == "__main__":
    if len(sys.argv) != 1: sys.exit("usage: example.py (no arguments)")
    print("tickets", total, "| products", products(TICKETS), "| test passed:", test(TICKETS)); assert total == 14 and products(TICKETS) == {1: 1, 2: 6, 3: 6}
    assert not test(TICKETS), "a prior that fails the test passes it"
    print("good at the start", good(())); assert good(()) == {1: 8, 2: 7, 3: 7} and likeliest() == [1]
    for i in (1, 2, 3): print(f"machine {i} first: after a loss {sum(left((i,)).values())} tickets, good on {good((i,))}; wins with {plan(i)[1]} of {total}")
    assert sum(left((1,)).values()) == 6 and good((1,)) == {1: 0, 2: 3, 3: 3} and sum(left((2,)).values()) == 7 and good((2,)) == {1: 4, 2: 0, 3: 5}
    rule = F(plan(1)[1], total); best = max(F(plan(i)[1], total) for i in (1, 2, 3))
    # every plan is a pair of machines (after a win nothing matters)
    direct = {q: F(sum(w for K, w in TICKETS.items() if set(q) & set(K)), total) for q in itertools.product((1, 2, 3), repeat=2)}
    assert max(direct.values()) == best and max(v for q, v in direct.items() if q[0] == 1) == rule == min(direct[1, 2], direct[1, 3])
    print("rule", rule, "best", best); assert rule == RULE, f"the rule wins with chance {rule}"; assert best == BEST, f"the best plan wins with chance {best}"
    # the priors named in the text: weights by set of good machines
    one = {K: 1 for K in TICKETS}; one[(1, 2)] = 2; assert test(one) and sorted(products(one).values()) == [1, 1, 2]
    print("weight 1 for every set, 2 for {1,2}: products", products(one), "| test passed:", test(one)); print("pass")
