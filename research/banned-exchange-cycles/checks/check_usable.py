"""Theorem 4 at n = 4, 5, 6: if every arc lies in a legal cycle and strong (conditional) RI holds for every profile, then
nothing is banned or the legal cycles are exactly those through one fixed agent.

Step 1  each witness (x, y, P, i) is turned into two profiles and checked, from the definitions, to be a worst-allotment RI
        failure for EVERY status of the cycles it does not mention.
Step 2  each witness, relabelled in all n! ways, gives one clause that a family with strong RI must satisfy. Together with
        'every arc lies in a legal cycle' and 'the family is none of the n+1 exceptions' these are handed to a SAT solver.
Step 3  the solver's LRAT refutation is replayed by the small checker below. The solver itself is not trusted.
usage: check_usable.py n path/to/cadical [witness file]"""
import sys, json, itertools, subprocess, tempfile, os
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
from model import *
def norm(c): k = c.index(min(c)); return tuple(c[k:]+c[:k])

def profiles(n, x, y, P, i):
    """agents that differ between x and y accept both objects: those in P like y's better, the others x's. In the 'before'
    profile nobody but the agent getting i in x accepts object i."""
    after = []
    for a in range(n):
        pair = (y[a], x[a]) if a in P else (x[a], y[a])
        after.append([o for o in dict.fromkeys(pair) if o != a] if pair[0] != a else [])
    j = y.index(i)
    before = [[o for o in l if not (a == j and o == i)] for a, l in enumerate(after)]
    return before, after

def witness_clause(n, w):
    """returns (legal cycles, banned cycles) under which the failure is certain, or raises"""
    x, y, P, i = tuple(w[0]), tuple(w[1]), set(w[2]), w[3]
    b, a = profiles(n, x, y, P, i)
    if not is_improvement(b, a, i): raise ValueError("not an improvement")
    pos = set(cycles_of(x)) | set(cycles_of(y))
    # banned = exactly those cycles which, alone, would weakly block x or y in the after-profile
    neg = set()
    for c in digraph_cycles(a, b):
        for z in (x, y):
            m = len(c); d = [rank(a, u, z[u]) - rank(a, u, c[(k+1) % m]) for k, u in enumerate(c)]
            if min(d) >= 0 and max(d) > 0: neg.add(c)
    if pos & neg: raise ValueError("contradictory")
    may = lambda c: c not in neg         # anything that could be legal
    must = lambda c: c in pos            # what is certainly legal
    for L in (b, a):                     # x stays a core allocation whatever the other statuses are
        if x not in set(allocations(L, must)) or blocked(L, may, x): raise ValueError("x not in core")
    if y not in set(allocations(a, must)) or blocked(a, may, y): raise ValueError("y not in core after")
    if not rank(a, i, y[i]) > rank(a, i, x[i]): raise ValueError("owner does not prefer x")
    for z in allocations(b, may):        # before: whatever is legal, every core allocation gives the owner at least x[i]
        if rank(b, i, z[i]) > rank(b, i, x[i]) and not blocked(b, must, z): raise ValueError("another core allocation before")
    return pos, neg

def build(n, wits):
    cy = all_cycles(n); idx = {c: k+1 for k, c in enumerate(cy)}; cl = set()
    for w in wits:
        pos, neg = witness_clause(n, w)
        for g in itertools.permutations(range(n)):
            f = lambda c: idx[norm(tuple(g[v] for v in c))]
            cl.add(tuple(sorted([-f(c) for c in pos] + [f(c) for c in neg])))
    out = sorted(cl)
    for a in range(n):
        for b in range(n):
            if a != b: out.append(tuple(idx[c] for c in cy if (a, b) in zip(c, c[1:]+c[:1])))
    for fam in [set(cy)] + [{c for c in cy if h in c} for h in range(n)]:
        out.append(tuple(-idx[c] if c in fam else idx[c] for c in cy))
    return len(cy), out

def check_lrat(clauses, path):
    db = {k+1: frozenset(c) for k, c in enumerate(clauses)}
    for line in open(path):
        t = line.split()
        if len(t) > 1 and t[1] == 'd':
            for q in t[2:-1]: db.pop(int(q), None)
            continue
        v = list(map(int, t)); z = v.index(0); cid, c, hints = v[0], v[1:z], v[z+1:-1]
        assign = {-l for l in c}; done = False
        for h in hints:
            if h < 0: raise ValueError("RAT step not supported")
            rest = [l for l in db[h] if -l not in assign]
            if not rest: done = True; break
            if len(rest) != 1: raise ValueError("hint is not unit")
            assign.add(rest[0])
        if not done: raise ValueError("step does not follow")
        db[cid] = frozenset(c)
        if not c: return True
    return False

def run(n, wits, cad):
    V, cl = build(n, wits)
    with tempfile.TemporaryDirectory() as d:
        f, p = os.path.join(d, "f.cnf"), os.path.join(d, "p.lrat")
        with open(f, "w") as h:
            h.write(f"p cnf {V} {len(cl)}\n"); h.writelines(" ".join(map(str, c))+" 0\n" for c in cl)
        r = subprocess.run([cad, "-q", "--lrat=1", "--no-binary", f, p], capture_output=True).returncode
        if r != 20: return False, V, len(cl)
        return check_lrat(cl, p), V, len(cl)

if __name__ == "__main__":
    n = int(sys.argv[1]); w = json.load(open(sys.argv[3] if len(sys.argv) > 3 else f"witnesses{n}.json"))
    ok, V, m = run(n, w, sys.argv[2])
    print(f"n={n}: {len(w)} witnesses verified, {V} cycles, {m} clauses, refutation", "VERIFIED" if ok else "NOT OBTAINED")
    assert (len(w), V, m) == {4: (8, 20, 125), 5: (42, 84, 4466), 6: (168, 409, 110617)}[n], "size differs"
    sys.exit(not ok)
