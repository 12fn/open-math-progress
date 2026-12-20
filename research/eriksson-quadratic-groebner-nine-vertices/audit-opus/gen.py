"""Referee: build the toric ideal of Eriksson's fully observed homogeneous
binary model on a nine-vertex tree from scratch and emit Singular scripts.

Columns: for each 0/1 labeling u of the 9 vertices, a(u)_{ij} = number of
directed edges (parent->child) with u_parent=i, u_child=j; order 00,01,10,11.
Trees given by parent arrays (vertex 0 = root) taken from proof.md, and
cross-checked here to be the 3 non-isomorphic full binary trees on 9 vertices.
"""
import itertools, re, sys, json
from pathlib import Path

PARENTS = {
    "comb": [0, 0, 1, 1, 3, 3, 5, 5],
    "fork": [0, 0, 1, 1, 3, 3, 4, 4],
    "split": [0, 0, 1, 1, 2, 2, 3, 3],
}


def canon(par, v=0):
    ch = [i + 1 for i, p in enumerate(par) if p == v]
    if not ch:
        return "()"
    assert len(ch) == 2
    return "(" + "".join(sorted(canon(par, c) for c in ch)) + ")"


def all_full_binary(k):  # k internal nodes, canonical strings
    if k == 0:
        return {"()"}
    out = set()
    for l in range(k):
        for a in all_full_binary(l):
            for b in all_full_binary(k - 1 - l):
                out.add("(" + "".join(sorted([a, b])) + ")")
    return out


def columns(par):
    edges = [(p, i + 1) for i, p in enumerate(par)]
    cols = {}
    for u in itertools.product([0, 1], repeat=9):
        a = [0, 0, 0, 0]
        for p, c in edges:
            a[2 * u[p] + u[c]] += 1
        cols.setdefault(tuple(a), []).append(u)
    return cols


def weights(tree):
    txt = Path(__file__).resolve().parent.parent.joinpath("proof.md").read_text()
    m = re.search(r"\*\*" + tree.capitalize() + r"\*\*\n\n(.*?)\n\n", txt, re.S)
    return [int(x) for x in m.group(1).split()]


if __name__ == "__main__":
    shapes = {canon(p) for p in PARENTS.values()}
    assert shapes == all_full_binary(4) and len(shapes) == 3, (shapes, all_full_binary(4))
    print("shapes ok: the three parent arrays are exactly the 3 full binary trees on 9 vertices")
    for tree, par in PARENTS.items():
        cols = columns(par)
        keys = sorted(cols, key=lambda a: (a[0] + a[1], a[0], a[2]))
        w = weights(tree)
        assert len(w) == len(keys), (tree, len(w), len(keys))
        nlin = sum(len(v) - 1 for v in cols.values())
        print(tree, "distinct columns", len(keys), "linear identifications", nlin)
        json.dump({"columns": [list(k) for k in keys], "weights": w},
                  open(f"{tree}_cols.json", "w"))
        N = len(keys)
        for char in (0, 2, 3):
            gens = ",".join(
                f"x({i})-" + "*".join(f"t({j+1})^{k[j]}" for j in range(4) if k[j])
                for i, k in enumerate(keys))
            s = f"""option(redSB); option(redTail);
ring R = {char},(t(1..4),x(0..{N-1})),(dp(4),wp({','.join(['8']*N)}));
ideal I = {gens};
ideal E = eliminate(I, t(1)*t(2)*t(3)*t(4));
ring S = {char},(x(0..{N-1})),(a({','.join(map(str,w))}),lp);
ideal E = imap(R,E);
ideal G = std(E);
G = simplify(G,1);
int mx = 0; int i;
for (i=1;i<=size(G);i++) {{ if (deg(G[i])>mx) {{mx=deg(G[i]);}} }}
print("NGENS " + string(size(G)) + " MAXDEG " + string(mx));
link l = ":w {tree}_gb_char{char}.txt";
for (i=1;i<=size(G);i++) {{ write(l, string(G[i])); }}
close(l);
quit;
"""
            Path(f"{tree}_char{char}.sing").write_text(s)
