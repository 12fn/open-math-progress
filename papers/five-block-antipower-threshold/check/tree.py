"""The case tree (Proposition "tree" of the paper), checked for all k >= 31 with z3 through lia.py.

Input: tree.json. Each node has a list D of consecutive defects between the two ends 0 and n of the word, and two flags
that say whether further defects may exist beyond the known ones on the left and on the right. The file supplies
only these lists, the way a node is split, and for each certificate the parity of the block length and ten reasons.
Everything else is computed here from the definitions in the paper:
  1. the splits of every node are exhaustive;
  2. every reason is a valid proof that two blocks differ, and every certificate has a reason for each pair of blocks;
  3. at every leaf, each integer point satisfies (1) or is covered by a certificate of the leaf or of an ancestor,
     or by the second five-block test.
Usage: tree.py [file] [leaves separated by commas]
"""
import json
import os
import sys
from itertools import combinations
from lia import And, Lin, Not, Or, Problem, need, var
from twotests import distance_bound, second_test

x, y = Lin({"x": 1}), Lin({"y": 1})
PAIRS = {frozenset(p) for p in combinations(range(5), 2)}


def structure(tree):
    children = {}
    for i, t in enumerate(tree):
        need(t["id"] == i and (t["parent"] is None or t["parent"] < i), "node numbers")
        children.setdefault(t["parent"], []).append(t)
    need(sorted(t["step"] for t in children[None]) ==
         sorted([g, e] for g in (0, 1) for e in ("none", "left", "right")), "six initial cases")
    for t in tree:
        steps = sorted(c["step"] for c in children.get(t["id"], []))
        s = t["split"]
        need(s in (None, "L", "R"), "split")
        need(steps == ([] if s is None else ["close" + s, "new" + s + "1", "new" + s + "2"]), "exhaustive split")
        if t["parent"] is None:
            gap, edge = t["step"]
            D = ["0"] + ["a"] * (edge != "left") + ["b"] + ["g"] * gap + ["c"] * (edge != "right") + ["n"]
            need(t["D"] == D and t["left"] == (edge != "left") and t["right"] == (edge != "right"), "initial case")
        else:
            P, D, step = tree[t["parent"]], t["D"], t["step"]
            left, right = P["left"], P["right"]
            if step == "closeL":
                ok, left = left and D == P["D"], False
            elif step == "closeR":
                ok, right = right and D == P["D"], False
            elif step[:4] == "newL":
                ok = left and D[:1] + D[2:] == P["D"] and D[1] not in P["D"]
            else:
                ok = right and D[:-2] + D[-1:] == P["D"] and D[-2] not in P["D"]
            need(ok and t["left"] == left and t["right"] == right, "step")
    return [t["id"] for t in tree if t["split"] is None]


def reasons_to_forms(t, cert):
    """Linear conditions on x, y and the defects under which all ten reasons are valid."""
    D = [var(v) for v in t["D"]]
    s = len(D) - 1
    first, last = int(t["left"]), s - int(t["right"])       # [D_q, D_{q+1}) is alternating for first <= q < last
    forms = [x, D[s] - x - 5 * y, y - 3]
    pairs = []
    for kind, i, j, p, q in cert["reasons"]:
        need(0 <= i < 5 and 0 <= j < 5 and i != j and first <= q < last, "reason")
        pairs.append(frozenset((i, j)))
        if kind == "defect":        # defect D_p is inside block i; the same place in block j is inside interval q
            need(1 <= p < s, "reason")
            image = D[p] + (j - i) * y
            forms += [D[p] - x - i * y - 1, x + (i + 1) * y - D[p] - 1, image - D[q] - 1, D[q + 1] - image - 1]
        else:                       # blocks i < j lie in alternating intervals p <= q and start with different letters
            need(kind == "start" and i < j and first <= p <= q, "reason")
            need(((j - i) * cert["parity"] + q - p) % 2 == 1, "parity")
            forms += [x + i * y - D[p], D[p + 1] - x - (i + 1) * y, x + j * y - D[q], D[q + 1] - x - (j + 1) * y]
    need(len(pairs) == 10 and set(pairs) == PAIRS, "ten pairs")
    return forms


def example(t, cert):
    """Test the reasons on the example point stored with the certificate, with literal words."""
    D, X, Y = cert["D"], cert["x"], cert["y"]
    m = dict(zip(t["D"], D), x=X, y=Y)
    need(Y % 2 == cert["parity"], "parity of the example")
    need(all(f.const + sum(c * m[v] for v, c in f.coef.items()) >= 0 for f in reasons_to_forms(t, cert)), "example")
    beyond = set(range(1, D[1]) if t["left"] else ()) | set(range(D[-2] + 1, D[-1]) if t["right"] else ())
    for defects in (set(D), set(D) | beyond, set(D) | {v for v in beyond if v % 3 == 0}):
        w = [0]
        for i in range(1, D[-1]):
            w.append(w[-1] if i in defects else 1 - w[-1])
        need(len({tuple(w[X + i * Y:X + (i + 1) * Y]) for i in range(5)}) == 5, "example word")


def leaf(tree, i, delta, drop=None):
    """The covering problem at leaf i when the marked run has length K - delta."""
    path = []
    while i is not None:
        path.append(tree[i])
        i = tree[i]["parent"]
    path.reverse()
    pr = Problem()
    k = var("k")
    K = 2 * k - 1
    gap, edge = path[0]["step"]
    a, c, u = var("0" if edge == "left" else "a"), var("n" if edge == "right" else "c"), var("g" if gap else "b")
    pr.equal = {"n": 6 * k + 4, "b": a + K - delta}
    if gap:
        pr.equal["g"] = var("b") + 1
    for t in path[1:]:              # defects at distance 1 from the previous one
        if t["step"] == "newL1":
            pr.equal[t["D"][1]] = var(t["D"][2]) - 1
        if t["step"] == "newR1":
            pr.equal[t["D"][-2]] = var(t["D"][-3]) + 1
    z, C = pr.z3, pr.constraints
    F1, F2 = var("b") - a, c - u
    D = path[-1]["D"]
    C += [z(k) >= 31, 7 * z(F2) >= 4 * z(K), z(F2) <= z(K)]
    C += [z(var(q) - var(p)) >= 1 for p, q in zip(D, D[1:])]
    count = {"L": 0, "R": 0}
    for t in path[1:]:
        E, step, side = t["D"], t["step"], t["step"][-1] if t["step"][:5] == "close" else t["step"][3]
        near, far = (var(E[1]), var("0")) if side == "L" else (var("n"), var(E[-2]))
        if step[:5] == "close":
            C.append(z(near - far) <= z(K))
            continue
        run = var(E[2]) - var(E[1]) if side == "L" else var(E[-2]) - var(E[-3])
        C += [z(run) <= z(K), z(run) == 1 if step[4] == "1" else z(run) >= 2]
        count[side] += 1
        if count[side] <= 2:
            F, T, d = (F1, a, a - var(E[1])) if side == "L" else (F2, var("n") - c, var(E[-2]) - c)
            C.append(distance_bound(pr, F, d, T))
            conditions = [d - 2]
            if count[side] == 2:    # d is the least distance >= 2 only if the defect found before has distance 1
                e = (a - var(E[2]) if side == "L" else var(E[-3]) - c) - 1
                conditions += [e, -e]
            second_test(pr, F, gap, d, T, conditions)
    for j in range(1, len(D) - 6):  # exclude the words with (1)
        e = [z(var(v)) for v in D[j:j + 6]]
        C.append(Not(And(z(k) % 10 == 5, 1 <= e[0], e[0] <= 4, *(
            e[i] == e[0] + z(f) for i, f in enumerate([Lin(), K, K + 1, 2 * K + 1, 2 * K + 2, 3 * K + 2])))))
    for t in path:
        for number, cert in enumerate(t["certificates"]):
            if (t["id"], number) != drop:
                pr.region(reasons_to_forms(t, cert), cert["parity"], eliminate=["x"])
    return pr


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "tree.json")
    with open(path) as f:
        tree = json.load(f)
    leaves = structure(tree)
    number = sum(len(t["certificates"]) for t in tree)
    print("%d nodes, %d leaves, %d certificates; splits are exhaustive" % (len(tree), len(leaves), number))
    for t in tree:
        for cert in t["certificates"]:
            reasons_to_forms(t, cert)
            example(t, cert)
    print("all reasons are valid, and each certificate gives five different blocks in its example words")
    only = [int(v) for v in sys.argv[2].split(",")] if len(sys.argv) > 2 else leaves
    for i in only:
        for delta in (0, 1):
            result = leaf(tree, i, delta).covered()
            need(result is None, "leaf %d, marked run K-%d: %s" % (i, delta, result))
        print("leaf %d: covered for all k >= 31" % i, flush=True)
    if len(sys.argv) <= 2:
        result = leaf(tree, 51, 0, drop=(51, 0)).covered()
        need(isinstance(result, dict), "control")
        print("control: without the certificate 0 of leaf 51 there is an uncovered point, as there should be")
        print("ALL LEAVES COVERED")


if __name__ == "__main__":
    main()
