"""Audit SAT model: does G = a(bP_2 v O_m) admit a local antimagic labelling
with exactly 3 vertex sums?  Written independently of the folder's code.

Reduction (justified in AUDIT.md, Sec. "SAT model"): with 3 colours each copy
uses all three colours; its m independent vertices share one colour (type);
every matching edge has its ends coloured by the two other colours, and by
swapping u_i<->v_i we may assume all u's in a copy get the same colour.
Copies are interchangeable, so only the multiset of type counts matters.
Colours are named so that copy-type counts are n_0>=n_1>=n_2.

For each type pattern we solve a SAT instance (one-hot label variables,
pseudo-Boolean equalities for "vertex sum == colour reference", disjunctive
distinctness of the three colour values).  Answer is 3-colourable iff some
pattern is SAT.  A SAT model is decoded and re-verified with mycheck.verify.
Usage: python3 sat3.py a b m [timeout_seconds_per_pattern]
"""
import sys, json, time, itertools, threading
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from enc import Enc
from pysat.solvers import Cadical153
from mycheck import verify


def patterns(a):
    out = []
    for n0 in range(a, 0, -1):
        for n1 in range(min(n0, a - n0), -1, -1):
            n2 = a - n0 - n1
            if n2 > n1 or n2 < 0:
                continue
            if n1 == 0:
                continue  # need >= 2 types
            out.append((n0, n1, n2))
    return out


def solve_pattern(a, b, m, pat, tlimit, symbreak=True, fixed=None):
    """fixed: optional dict edge_index -> label, imposed as unit assumptions (model validation)."""
    q = a * b * (2 * m + 1)
    pool = IDPool()
    E_ = Enc(pool)
    edges = []
    for c in range(a):
        for i in range(b):
            edges.append((("u", c, i), ("v", c, i)))
            for j in range(m):
                edges.append((("u", c, i), ("x", c, j)))
                edges.append((("v", c, i), ("x", c, j)))
    E = len(edges)
    assert E == q
    X = [[pool.id(("e", e, l)) for l in range(1, q + 1)] for e in range(E)]
    for e in range(E):
        E_.exactly_one(X[e])
    for l in range(q):
        E_.exactly_one([X[e][l] for e in range(E)])
    W = q.bit_length()
    BITS = []
    for e in range(E):
        vec = []
        for k in range(W):
            z = pool.id(("bit", e, k))
            have = [X[e][l - 1] for l in range(1, q + 1) if l >> k & 1]
            for h in have:
                E_.cl.append([-h, z])
            E_.cl.append([-z] + have)
            vec.append(z)
        BITS.append(vec)
    inc = {}
    for e, (x, y) in enumerate(edges):
        inc.setdefault(x, []).append(e)
        inc.setdefault(y, []).append(e)
    SUM = {v: E_.sum([BITS[e] for e in es]) for v, es in inc.items()}
    types = []
    for k, n in enumerate(pat):
        types += [k] * n
    colour_of = {}
    for c in range(a):
        t = types[c]
        rest = [k for k in range(3) if k != t]
        for j in range(m):
            colour_of[("x", c, j)] = t
        for i in range(b):
            colour_of[("u", c, i)] = rest[0]
            colour_of[("v", c, i)] = rest[1]
    ref = {}
    for vtx, k in colour_of.items():
        ref.setdefault(k, vtx)
    assert len(ref) == 3
    for vtx, k in colour_of.items():
        if vtx != ref[k]:
            E_.equal(SUM[vtx], SUM[ref[k]])
    for k1, k2 in itertools.combinations(range(3), 2):
        E_.distinct(SUM[ref[k1]], SUM[ref[k2]])

    def eidx(c, i, kind, j=None):
        base = (c * b + i) * (2 * m + 1)
        if kind == "m":
            return base
        return base + 1 + 2 * j + (0 if kind == "u" else 1)

    if symbreak:
        for c in range(a):
            for i in range(b - 1):
                E_.less(BITS[eidx(c, i, "m")], BITS[eidx(c, i + 1, "m")])
            for j in range(m - 1):
                E_.less(BITS[eidx(c, 0, "u", j)], BITS[eidx(c, 0, "u", j + 1)])
        for c in range(a - 1):
            if types[c] == types[c + 1]:
                E_.less(BITS[eidx(c, 0, "m")], BITS[eidx(c + 1, 0, "m")])
    cnf = E_.cl
    nv, nc = pool.top, len(cnf)
    s = Cadical153(bootstrap_with=cnf)
    t0 = time.time()
    assum = [X[e][l - 1] for e, l in (fixed or {}).items()]
    res = s.solve(assumptions=assum)  # wall-clock limit is imposed externally (timeout)
    dt = time.time() - t0
    model = s.get_model() if res else None
    s.delete()
    if res:
        mset = set(v for v in model if v > 0)
        lab = [None] * E
        for e in range(E):
            for l in range(q):
                if X[e][l] in mset:
                    lab[e] = l + 1
        rows = []
        for c in range(a):
            for i in range(b):
                r = [lab[eidx(c, i, "m")]]
                for j in range(m):
                    r += [lab[eidx(c, i, "u", j)], lab[eidx(c, i, "v", j)]]
                rows.append(r)
        cols = verify(a, b, m, rows)
        assert len(cols) == 3, cols
        return "SAT", dt, nv, nc, rows
    return ("UNSAT" if res is False else "UNKNOWN"), dt, nv, nc, None


if __name__ == "__main__":
    a, b, m = map(int, sys.argv[1:4])
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 600
    overall = "UNSAT"
    for pat in patterns(a):
        st, dt, nv, nc, rows = solve_pattern(a, b, m, pat, tl)
        print(f"({a},{b},{m}) pattern {pat}: {st} in {dt:.1f}s vars={nv} clauses={nc}", flush=True)
        if st == "SAT":
            print("WITNESS", json.dumps([a, b, m, rows]), flush=True)
            overall = "SAT"
            break
        if st == "UNKNOWN":
            overall = "UNKNOWN"
    print(f"RESULT ({a},{b},{m}) three-colourable: {overall}", flush=True)
