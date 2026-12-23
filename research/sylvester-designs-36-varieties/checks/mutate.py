#!/usr/bin/env python3
"""Mutation test: check.py must accept the certificate and reject every corrupted copy."""
import copy, json, os, random
import check
C = json.load(open(os.path.join(check.here, "certificate.json")))
quiet = lambda *a: None
check.run(C, False, quiet); print("original accepted")
# Positive control: exchanging the two centres in a replicate of six stars only relabels the graph,
# so the result is another genuine Sylvester design and must be accepted.
c = copy.deepcopy(C); R = c["design"][2]; R[0][0], R[1][0] = R[1][0], R[0][0]
check.run(c, False, quiet); print("switched Sylvester design accepted (as it should be)")
random.seed(1); muts = []
def m(name, f):
    c = copy.deepcopy(C); f(c); muts.append((name, c))
def swap(c, r):
    R = c["design"][r]; R[0][0], R[1][1] = R[1][1], R[0][0]
for r in range(8): m("swap two points in replicate %d" % (r + 1), lambda c: swap(c, r))
m("repeat a point in a block", lambda c: c["design"][3][0].__setitem__(0, c["design"][3][0][1]))
m("drop a replicate", lambda c: c["design"].pop())
m("replace replicate 8 by a copy of replicate 1", lambda c: c["design"].__setitem__(7, c["design"][0]))
m("claim p >= 112 for q=1", lambda c: c.update(p_min_q1=112))
m("use only p >= 106 for q=1", lambda c: c.update(p_min_q1=106))
m("claim p >= 118 for q=0", lambda c: c.update(p_min_q0=118))
m("ceiling too small", lambda c: c.update(ceiling="85492928452/100000000000"))
m("ceiling = Sylvester value", lambda c: c.update(ceiling="7007/8196"))
m("bad nodes q=1", lambda c: c.update(nodes_q1=["-7/2", "-1", "3"]))
m("bad nodes q=0", lambda c: c.update(nodes_q0=["-3", "-1", "2"]))
m("wrong pentagon count", lambda c: c.update(low_pentagon_count=136))
m("delete an edge", lambda c: c["low_pentagon_graph"].pop())
def sw(c):
    E = c["low_pentagon_graph"]; S = {frozenset(e) for e in E}
    while True:
        i, j = random.sample(range(90), 2); (a, b), (x, y) = E[i], E[j]
        if len({a, b, x, y}) == 4 and frozenset((a, x)) not in S and frozenset((b, y)) not in S:
            E[i], E[j] = [a, x], [b, y]; return
for k in range(5): m("edge switch %d" % k, sw)
bad = 0
for name, c in muts:
    try: check.run(c, False, quiet); print("ACCEPTED (bad):", name); bad += 1
    except SystemExit as e: print("rejected: %-45s %s" % (name, e))
# mutate the analytic inputs as well
def analytic(name, f, attr, val):
    global bad
    old = getattr(check, attr); setattr(check, attr, val)
    try: f(); print("ACCEPTED (bad):", name); bad += 1
    except SystemExit as e: print("rejected: %-45s %s" % (name, e))
    setattr(check, attr, old)
analytic("wrong Sylvester multiplicities", check.moments_check, "SPEC", [(5, 1), (2, 15), (-1, 12), (-3, 8)])
analytic("comparison value raised by 1/10^5", check.exclusions, "SYL", check.SYL + check.RF([1], [10**5]))
raise SystemExit("MUTATION TEST FAILED" if bad else print("ALL %d MUTANTS REJECTED" % (len(muts) + 2)))
