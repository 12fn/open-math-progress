"""Mutation test: every checker must accept the true object and reject corrupted copies of it.
A corrupted certificate can still be a true statement (for example, moving an irrelevant entry). So each kind of
corruption below is one that must make the statement false, except the random ones, where the verdict of the checker is
compared with an independent evaluation by the C++ program's method (single-cycle blocking).
usage: mutation.py path/to/cadical"""
import sys, json, copy, random, itertools, subprocess, tempfile, os
if not __debug__: raise SystemExit('run without -O')      # the checks are asserts
from model import *
import check_certs, check_usable, check_rules
from check_usable import build, check_lrat, witness_clause

def core2(L, legal):
    """second evaluation of the core: blocked iff some single legal cycle weakly blocks"""
    cy = [c for c in digraph_cycles(L) if legal(c)]
    def bl(z):
        for c in cy:
            d = [rank(L, u, z[u]) - rank(L, u, c[(k+1) % len(c)]) for k, u in enumerate(c)]
            if min(d) >= 0 and max(d) > 0: return True
        return False
    return [z for z in allocations(L, legal) if not bl(z)]

def second_opinion(c):
    b, a, i = c["before"], c["after"], c["owner"]
    if not is_improvement(b, a, i): return False
    ban = {tuple(x) for x in c["banned"]}; allow = {tuple(x) for x in c["allowed"]}
    cyc = digraph_cycles(b, a)
    if ban & allow: return False
    if c["rest"] == "free" and (not (ban | allow) <= set(cyc) or any(len(x) == 2 for x in ban)): return False
    free = [x for x in cyc if len(x) > 2 and x not in ban | allow] if c["rest"] == "free" else []
    for r in range(len(free)+1):
        for extra in itertools.combinations(free, r):
            if c["rest"] == "banned": legal = lambda x: x in allow
            else: legal = lambda x: x not in ban and x not in extra
            A, B = core2(b, legal), core2(a, legal)
            if not A or not B: return False
            p = [rank(b, i, z[i]) for z in A]; q = [rank(a, i, z[i]) for z in B]
            if not {"unique": len(A) == len(B) == 1 and q[0] > p[0], "best": min(q) > min(p), "worst": max(q) > max(p)}[c["kind"]]: return False
    return True

def main(cad):
    rnd = random.Random(1); certs = json.load(open("certificates.json")); rej = tot = 0
    for c in certs:
        assert check_certs.check(c) is None and second_opinion(c)
        M = []
        m = copy.deepcopy(c); m["before"], m["after"] = m["after"], m["before"]; M.append(("reversed change", m))
        m = copy.deepcopy(c); m["after"] = m["before"]; M.append(("no change", m))
        m = copy.deepcopy(c); m["owner"] = (m["owner"]+1) % len(m["before"]); M.append(("wrong owner", m))
        m = copy.deepcopy(c); m["banned"] = []; m["allowed"] = [list(x) for x in digraph_cycles(c["before"], c["after"])]; m["rest"] = "allowed"; M.append(("nothing banned", m))
        for name, m in M:
            assert check_certs.check(m) is not None, (c["name"], name); rej += 1
    agree = bad = 0
    for _ in range(1500):
        c = copy.deepcopy(rnd.choice([c for c in certs if len(c["before"]) <= 5])); a = rnd.randrange(len(c["before"])); L = c[rnd.choice(["before", "after"])]
        k = rnd.randrange(4)
        if k == 0 and L[a]: L[a].pop(rnd.randrange(len(L[a])))
        elif k == 1: rnd.shuffle(L[a])
        elif k == 2:
            o = rnd.randrange(len(L))
            if o != a and o not in L[a]: L[a].insert(rnd.randrange(len(L[a])+1), o)
        elif c["banned"] and c["allowed"]:
            c["banned"], c["allowed"] = c["allowed"], c["banned"]
        v = check_certs.check(c) is None; assert v == second_opinion(c), c
        agree += 1; bad += not v
    print(f"certificates: {len(certs)} accepted, {rej} falsified copies rejected; {agree} random edits, {bad} rejected, second evaluation agrees on all")

    # Witnesses. Copies with x = y must be rejected. Randomly edited copies may be true, so every accepted one is confirmed by
    # the second evaluation: with its legal cycles legal and its banned ones banned, the worst allotment falls, whatever the
    # status of the other cycles (all cases, or 64 random ones).
    for n in (4, 5):
        W = json.load(open(f"witnesses{n}.json")); r = acc = 0
        for w in W:
            witness_clause(n, w)
            try: witness_clause(n, [w[0], w[0], w[2], w[3]])
            except ValueError: pass
            else: raise SystemExit("accepted a witness with x = y")
        for _ in range(600):
            w = copy.deepcopy(rnd.choice(W)); k = rnd.randrange(4)
            if k == 0: w[3] = rnd.randrange(n)
            elif k == 1: w[2] = sorted(set(w[2]) ^ {rnd.randrange(n)})
            elif k == 2: w[0], w[1] = w[1], w[0]
            else: rnd.shuffle(w[rnd.randrange(2)])
            try: pos, neg = witness_clause(n, w)
            except ValueError: r += 1; continue
            acc += 1; b, a = check_usable.profiles(n, tuple(w[0]), tuple(w[1]), set(w[2]), w[3])
            free = [c for c in digraph_cycles(b, a) if c not in pos and c not in neg]
            st = list(itertools.product((0, 1), repeat=len(free))) if len(free) <= 6 else [tuple(rnd.randrange(2) for _ in free) for _ in range(64)]
            for bits in st:
                leg = pos | {c for c, t in zip(free, bits) if t}; A, B = (core2(L, lambda c: c in leg) for L in (b, a))
                assert A and B and max(rank(a, w[3], z[w[3]]) for z in B) > max(rank(b, w[3], z[w[3]]) for z in A), w
        print(f"n={n}: {len(W)} witnesses accepted, their x=y copies rejected; 600 random edits: {r} rejected, {acc} accepted and confirmed true")

    n = 4; V, cl = build(n, json.load(open("witnesses4.json")))
    with tempfile.TemporaryDirectory() as d:
        f, p, q = (os.path.join(d, x) for x in ("f.cnf", "p.lrat", "q.lrat"))
        with open(f, "w") as h: h.write(f"p cnf {V} {len(cl)}\n"); h.writelines(" ".join(map(str, c))+" 0\n" for c in cl)
        assert subprocess.run([cad, "-q", "--lrat=1", "--no-binary", f, p], capture_output=True).returncode == 20
        assert check_lrat(cl, p); lines = open(p).read().splitlines(); adds = [k for k, l in enumerate(lines) if l.split()[1] != 'd']
        def rejected(clauses, ls):
            open(q, "w").write("\n".join(ls)+"\n")
            try: return not check_lrat(clauses, q)
            except (ValueError, KeyError): return True
        assert rejected(cl, [l for k, l in enumerate(lines) if k != adds[-1]]); r = 1       # no empty clause at the end
        for k in adds:                                                                       # drop the last hint of a step
            t = lines[k].split(); assert rejected(cl, lines[:k]+[" ".join(t[:-2]+["0"])]+lines[k+1:]); r += 1
        # without the clauses that exclude the exceptions the formula is satisfiable, so no proof can pass
        with open(f, "w") as h: h.write(f"p cnf {V} {len(cl)-1}\n"); h.writelines(" ".join(map(str, c))+" 0\n" for c in cl[:-1])
        assert subprocess.run([cad, "-q", f], capture_output=True).returncode == 10
        assert rejected(cl[:-1], lines); r += 1
    print(f"refutation: accepted; {r} corrupted refutations rejected")
    # rule X with a shared arc, or with the wrong cycle banned, must fail
    for args in ((0, 0, 0, 1), (0, 1, 0, 2), (1, 0, 2, 0)):
        try: check_rules.rule_X(*args)
        except AssertionError: continue
        raise SystemExit(f"rule X accepted for the shape {args}, where the cycles share an arc")
    print("rule X: three shapes with a shared arc rejected")
main(sys.argv[1])
