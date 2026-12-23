"""Independent check of the proof tree for Theorem 5 (every arc in a legal cycle of length <= 4).

Uses only the Python standard library and tree4.json; it shares no code with the search that found the tree.
Agents are digits, a cycle is a string. Pool: 7 agents, 0..6. For every node of the tree the program checks
 1. that every cycle of length 2, 3 or 4 through the node's arc, up to renaming agents not yet named, is listed as refuted, is
    listed as surviving (and has a child node), or is already banned;
 2. that every rule used is an instance of X, T' or R (every-n.md, section 1), recognised from the common segments, and that
    the market in the proof of the rule does fail RI-worst: both strong cores are listed for every status of the other cycles;
 3. that the rules refute the witness by unit propagation (with case splits on a rule's alternatives if necessary)."""
import json, os, sys
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
from itertools import permutations
W = 7
SIZE = (11, 106, 102)      # nodes, refuted witnesses, different rule instances of tree4.json
def norm(c):
    k = c.index(min(c)); return c[k:] + c[:k]
def arcs(c): return {c[i]: c[(i + 1) % len(c)] for i in range(len(c))}

# ---- rules recognised from common segments
def segments(C, D):
    """common segments of C in the order of C: list of tuples; None if C and D are equal or disjoint"""
    nc, nd = arcs(C), arcs(D); com = [v for v in C if v in nd]
    if not com or norm(C) == norm(D): return None
    pc = {b: a for a, b in nc.items()}
    starts = [v for v in com if not (pc[v] in nd and nd[pc[v]] == v)]
    out = []
    for v in starts:
        s = [v]
        while s[-1] in nd and nc[s[-1]] == nd[s[-1]]: s.append(nc[s[-1]])
        out.append(tuple(s))
    return out
def hybrid(C, D, s, t):
    """from segment s along C to segment t, then along D back to s"""
    nc, nd = arcs(C), arcs(D); r = list(s); v = nc[s[-1]]
    while v != t[0]: r.append(v); v = nc[v]
    r += t; v = nd[t[-1]]
    while v != s[0]: r.append(v); v = nd[v]
    assert len(set(r)) == len(r)
    return norm(''.join(r))
def allowed(C, D):
    """{set of alternatives: [(agents preferring D, improved agent, agent j that starts to accept it), ...]} for the pair C, D.
    The improved agent must be a common segment by itself (conditions in rules X, T', R)."""
    S = segments(C, D); out = {}
    if S is None: return out
    first = {s[0]: k for k, s in enumerate(S)}
    order = [first[v] for v in D if v in first]
    k0 = order.index(0); order = order[k0:] + order[:k0]; q = len(S)
    last = [s[-1] for s in S]; pred = {b: a for a, b in arcs(D).items()}
    def add(alts, prefD, imp):
        if len(S[imp]) == 1:
            out.setdefault(frozenset(alts), []).append((frozenset(last[k] for k in prefD), S[imp][0], pred[S[imp][0]]))
    if q == 2:
        for s in (0, 1): add([hybrid(C, D, S[s], S[1 - s])], [1 - s], s)
    if q == 3 and order == [0, 2, 1]:
        for a in range(3):
            b, c = (a + 1) % 3, (a + 2) % 3
            add([hybrid(C, D, S[a], S[b]), hybrid(C, D, S[b], S[c])], [b, c], a)
    if q == 4 and order == [0, 3, 2, 1]:
        for a in range(4):
            b, c, d = (a + 1) % 4, (a + 2) % 4, (a + 3) % 4
            add([hybrid(C, D, S[a], S[b]), hybrid(C, D, S[c], S[d])], [b, d], a)
    return out

# ---- every rule used, checked by listing the strong cores of an explicit market
def failure(C, D, alts, prefD, i, j):
    """everybody accepts the successors on C and D only; prefD prefer D, the others C. If all of alts are banned, i's worst core
    allotment falls when j starts to accept i, whatever the status of the remaining cycles"""
    nc, nd = arcs(C), arcs(D); after = {}
    for v in set(C) | set(D):
        l = [m[v] for m in ((nd, nc) if v in prefD else (nc, nd)) if v in m]
        after[v] = list(dict.fromkeys(l))
    before = {a: [o for o in l if not (a == j and o == i)] for a, l in after.items()}
    if before == after: return False
    def cycles(pref):
        out = []; V = sorted(pref)
        def ext(p):
            for o in pref[p[-1]]:
                if o == p[0]: out.append(''.join(p))
                elif o > p[0] and o not in p: ext(p + [o])
        for v in V: ext([v])
        return out
    def core(pref, legal):
        rk = lambda a, o: pref[a].index(o) if o in pref[a] else 9
        cy = [c for c in cycles(pref) if c in legal]; al = []
        def rec(k, z):
            al.append(dict(z))
            for t in range(k, len(cy)):
                if all(z[a] == a for a in cy[t]): y = dict(z); y.update(arcs(cy[t])); rec(t + 1, y)
        rec(0, {a: a for a in pref})
        def bl(c, z):
            n = arcs(c); d = [(rk(a, n[a]), rk(a, z[a])) for a in c]
            return all(x <= y for x, y in d) and any(x < y for x, y in d)
        return [z for z in al if not any(bl(c, z) for c in cy)]
    allc = set(cycles(after)); must = {norm(C), norm(D)}; assert must <= allc
    free = sorted(allc - must - set(alts))
    for m in range(2 ** len(free)):
        L = must | {free[k] for k in range(len(free)) if m >> k & 1}
        a, b = core(after, L), core(before, L)
        if not a or not b: return False
        w = lambda pr, co: max((pr[i].index(z[i]) if z[i] in pr[i] else 9) for z in co)
        if not w(after, a) > w(before, b): return False
    return True
OK = {}
def rule_ok(A, B):
    """is 'A legal => some cycle of B legal' an instance of a rule, confirmed by its market?"""
    key = (tuple(sorted(map(norm, A))), frozenset(map(norm, B)))
    if key not in OK:
        OK[key] = any(failure(C, D, key[1], *w) for C, D in (A, A[::-1]) for w in allowed(C, D).get(key[1], []))
    return OK[key]

# ---- refutation
def refuted(true, false, rules):
    true, false = set(true), set(false)
    while True:
        if true & false: return True
        split = None; ch = False
        for A, B in rules:
            if B & true: continue
            if set(A) <= true:
                rest = B - false
                if not rest: return True
                if len(rest) == 1: true |= rest; ch = True
                else: split = rest
        if not ch: break
    if split is None: return False
    return all(refuted(true | {x}, false, rules) for x in split)

def main(path, check_size=False):
    nodes = {x['path']: x for x in json.load(open(path))}; seen = set(); count = [0, 0]
    pool = '0123456'
    def go(path, k, true, false):
        x = nodes[path]; seen.add(path); assert x['k'] == k; a, b = x['arc']; assert int(a) < k and int(b) < k
        steps = {s['witness']: s for s in x['steps']}; assert len(steps) == len(x['steps'])
        false = set(false); kids = []; todo = set()
        for l in (2, 3, 4):
            for mid in permutations(pool, l - 2):
                if a in mid or b in mid: continue
                todo.add(norm(a + b + ''.join(mid)))
        for w, s in steps.items():                     # in the order of the file
            assert w[0] == a and w[1] == b
            new = [v for v in w if int(v) >= k]; assert new == list(pool[k:k + len(new)])
            if s.get('survives'): kids.append((w, k + len(new), true | {norm(w)}, set(false)))
            else:
                R = []
                for A, B in s['rules']:
                    assert len(A) == 2
                    assert rule_ok(A, B), (A, B)
                    R.append((tuple(map(norm, A)), frozenset(map(norm, B)))); count[1] += 1
                assert refuted(true | {norm(w)}, false, R), (path, w); count[0] += 1
            # from here on every instance of the pattern w may be assumed banned
            for im in permutations(pool[k:], len(new)):
                d = dict(zip(new, im)); false.add(norm(''.join(d.get(v, v) for v in w)))
        assert todo <= false, (path, todo - false)      # every possible witness was treated
        for w, k2, t, f in kids: go(path + ' ' + w, k2, t, f)
    go('0123', 4, {'0123'}, {'01'} | {norm('01' + v) for v in '23456'})
    assert seen == set(nodes)
    if check_size: assert (len(seen), count[0], len(OK)) == SIZE, "size differs"
    print("rules: %d different instances of X, T', R used, each confirmed by listing cores" % len(OK))
    print("tree: %d nodes, %d witnesses refuted with %d uses of rules, all correct" % (len(seen), count[0], count[1]))
if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tree4.json'), True)
