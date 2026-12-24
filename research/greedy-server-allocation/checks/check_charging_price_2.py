"""The two charging-station examples from the balance equations of the Markov chain, exactly. No code is shared with
check_charging_price.py.  Six places on a ring: 0 wait at station 1, 1 drive to 2, 2 charge at 2, 3 wait at station 2,
4 drive to 1, 5 charge at 1.  Integer weights for all states are proposed, and then only two facts are used:
the weights are positive and satisfy the balance equation in every single state, and every state can be reached from
every other one.  Such a chain has one stationary law, so the weights, divided by their sum, are that law."""
import sys
from fractions import Fraction as F
from itertools import combinations
from math import lcm
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("unknown argument: this program takes none")
ARRIVAL, TRIP, CHARGE = 10, F(1, 3), F(1, 2)             # customers per unit of time at each station; mean times

def rate(place, n, chargers):
    if place in (0, 3): return ARRIVAL * (n > 0)
    if place in (1, 4): return n / TRIP
    return min(n, chargers[1] if place == 2 else chargers[0]) / CHARGE

balanced = 0
def throughput(fleet, chargers):
    global balanced
    states = []
    for cut in combinations(range(fleet + 5), 5):
        b = (-1,) + cut + (fleet + 5,); states.append(tuple(b[i + 1] - b[i] - 1 for i in range(6)))
    # proposed weights: one factor per place, made integral
    factor = []
    for p in range(6):
        f = [F(1)]
        for n in range(1, fleet + 1): f.append(f[-1] / rate(p, n, chargers))
        d = 1
        for x in f: d = lcm(d, x.denominator)
        factor.append([int(x * d) for x in f])
    w = {}
    for s in states:
        x = 1
        for p in range(6): x *= factor[p][s[p]]
        w[s] = x
    assert all(x > 0 for x in w.values())
    move = lambda s, p: tuple(n - (i == p) + (i == (p + 1) % 6) for i, n in enumerate(s))
    into = dict.fromkeys(states, 0); after = {}
    for s in states:
        after[s] = [move(s, p) for p in range(6) if s[p]]
        for p in range(6):
            if s[p]: into[move(s, p)] += w[s] * rate(p, s[p], chargers)
    for s in states:
        assert into[s] == w[s] * sum(rate(p, s[p], chargers) for p in range(6)), "balance equation"
        balanced += 1
    before = {s: [] for s in states}
    for s in states:
        for t in after[s]: before[t].append(s)
    for graph in (after, before):                       # everything is reached from one state, and it from everything
        seen = {states[0]}; todo = [states[0]]
        while todo:
            for t in graph[todo.pop()]:
                if t not in seen: seen.add(t); todo.append(t)
        assert len(seen) == len(states), "states that cannot be reached"
    total = sum(w.values())
    flow = [sum(w[s] * rate(p, s[p], chargers) for s in states) / F(total) for p in range(6)]
    assert len(set(flow)) == 1, "the flow is not the same at all places"
    return flow[0], len(states)

if __name__ == "__main__":
    tried = 0
    for fleet, price, size, options, best, stop, top in (
            (5, F(1, 3), 252, [(a, b) for a in range(1, 6) for b in range(1, 6)], (2, 2),
             F(72770401, 84519786), F(429954332, 417018351)),
            (10, F(1, 2), 3003, [(1, 1), (1, 2), (2, 1), (3, 3)], (3, 3),
             F(6944881738917631, 8882939479756769), F(66186606923043, 48200533729244))):
        profit = {}
        for v in options:
            t, n = throughput(fleet, v); assert n == size; profit[v] = t - price * sum(v); tried += 1
        assert profit[1, 1] == stop and profit[best] == top, "printed profits"
        assert profit[1, 2] < stop and profit[2, 1] < stop, "the rule stops at (1,1)"
        assert all(x < top for v, x in profit.items() if v != best), "the best allocation"
        print("fleet", fleet, "price", price, "stops at (1,1) with", stop, "= %.6f;" % stop, best, "gives", top, "= %.6f" % top)
    assert tried == 29 and balanced == 25 * 252 + 4 * 3003
    print(balanced, "balance equations hold exactly"); print("CHECK PASSED")
