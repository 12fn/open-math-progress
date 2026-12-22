"""Offline verification, Python 3.10+. All checks use exact integers.

The target matrices are read from targets.json. With --source the program
also compares them, and the earlier designs, with the catalogue files that
fetch.sh downloads.
"""

from pathlib import Path
import json, bz2, re, sys
import xml.etree.ElementTree as XML
from collections import Counter
from itertools import combinations
from math import comb
from spectrum import window
from small import possible

ROOT = Path(__file__).resolve().parent
SIZES = {(10, 6): 89, (12, 2): 2, (13, 4): 1, (14, 3): 1, (14, 5): 1}
OPEN = {19, 22, 23, 25, 26, 36, 57, 62, 68, 77, 79, 82, 87}
NO = {38, 39, 40, 41, 42, 43, 44, 52, 63}
EARLY = {1, 2, 5, 6, 24, 27, 31, 37}
OTHER = [
    (12, 2, 5, 120),
    (13, 4, 5, 65),
    (14, 3, 5, 84),
    (14, 3, 6, 56),
    (14, 3, 7, 40),
    (14, 5, 6, 63),
    (14, 5, 7, 58),
]
PERIOD = {
    (10, 5): 18,
    (12, 5): 132,
    (13, 5): 39,
    (14, 5): 182,
    (14, 6): 91,
    (14, 7): 26,
}


def require(test, *why):
    if not test:
        raise ValueError(why)


def readxml(pattern):
    paths = list((ROOT / "source").glob(pattern + ".txt.bz2"))
    require(len(paths) == 1, "catalogue file missing, run bash fetch.sh", pattern)
    path = paths[0]
    root = XML.fromstring(bz2.decompress(path.read_bytes()))
    for tag in root.iter():
        tag.tag = tag.tag.split("}")[-1]
    require(int(root.attrib["no_designs"]) == len(root.find("designs")), pattern)
    return root


def blocks(node):
    B = [[int(x.text) for x in e] for e in node.findall("blocks/block")]
    require(len(B) == int(node.attrib["b"]), "XML block count")
    return B


def zero(v):
    return tuple((0,) * v for _ in range(v))


def targets():
    """The 94 discrepancy matrices, by (v, q) and catalogue graph number."""
    raw = json.loads((ROOT / "targets.json").read_text())
    require(set(raw) == {f"{v}-{q}" for v, q in SIZES}, "target settings")
    result = {}
    for (v, q), n in SIZES.items():
        L = raw[f"{v}-{q}"]
        require(list(L) == [str(g) for g in range(1, n + 1)], "target numbers", v, q)
        for g, D in L.items():
            require(
                len(D) == v
                and all(len(r) == v and all(type(x) == int for x in r) for r in D)
                and all(D[i][i] == 0 and sum(D[i]) == q for i in range(v))
                and all(D[i][j] == D[j][i] for i in range(v) for j in range(i)),
                "target matrix",
                v,
                q,
                g,
            )
        result[v, q] = {int(g): tuple(map(tuple, D)) for g, D in L.items()}
    return result


def catalogue(v, q):
    L = readxml(f"v{v}-q{q}-x*.ga").find("designs")
    result = {}
    for g, item in enumerate(L, 1):
        require(item.get("id") == f"v{v}-q{q}-g{g}", v, q, g)
        if g > SIZES[v, q]:
            continue
        notes = [
            x.text
            for x in item.iter("note")
            if "is an E-optimal discrepancy matrix" in x.text
        ]
        (note,) = notes
        match = re.fullmatch(
            r"The (?:(\d+)-complement of the )?adjacency matrix is an E-optimal discrepancy matrix for \(v,q\)=\((\d+),(\d+)\)",
            note,
        )
        require(match and match.groups()[1:] == (str(v), str(q)), note)
        m = int(match[1] or 0)
        A = [[m * int(i != j) for j in range(v)] for i in range(v)]
        for i, j in blocks(item):
            require(0 <= i < j < v, "edge")
            A[i][j] += -1 if m else 1
            A[j][i] = A[i][j]
        require(all(sum(r) == q for r in A), "graph degree")
        result[g] = tuple(map(tuple, A))
    require(len(result) == SIZES[v, q], v, q)
    return result


def verify(B, v, q, k, b, D, simple=True):
    require(type(B) == list and len(B) == b and b * k % v == 0, "block count")
    R = b * k // v
    lam, rem = divmod(R * (k - 1), v - 1)
    require(rem == q, "excess")
    # Multiply incidence by its transpose, using row bit sets.
    rows = [0] * v
    used = set()
    for h, S in enumerate(B):
        require(
            type(S) == list
            and len(S) == k
            and all(type(i) == int and 0 <= i < v for i in S),
            "entry",
        )
        T = frozenset(S)
        require(len(T) == k and (not simple or T not in used), "binary/simple")
        used.add(T)
        for i in T:
            rows[i] |= 1 << h
    hist = Counter()
    for i, x in enumerate(rows):
        require(x.bit_count() == R, "replication", i)
        for j in range(i):
            actual = (x & rows[j]).bit_count()
            require(actual == lam + D[i][j], "pair", i, j, actual, lam + D[i][j])
            hist[actual] += 1
    return dict(sorted(hist.items()))


def early():
    """The eight 12-block designs, read from the incidence rows in Designs.lean."""
    text = (ROOT / "lean/Designs.lean").read_text()
    found = {}
    for g, rows in re.findall(
        r"theorem d10_6_5_12_g(\d+) :.*?refine ⟨\[([\d, ]+)\], \?_⟩", text, re.S
    ):
        R = [int(x) for x in rows.split(",")]
        require(len(R) == 10 and max(R) < 1 << 12, "early rows", g)
        found[int(g)] = [[i for i in range(10) if R[i] >> h & 1] for h in range(12)]
    require(set(found) == EARLY, "early list")
    return found


def archive(b, G):
    root = readxml(f"v10-q6-k5-b{b}-ext1.ig*")
    if b == 30:
        notes = [x.text.strip() for x in root.findall("info/note")]
        require(
            any(x.endswith("#38-44,52,63") for x in notes)
            and any(x.endswith("#" + ",".join(map(str, sorted(OPEN)))) for x in notes),
            "XML exceptions",
        )
    found = {}
    for item in root.find("designs"):
        g = int(item.get("id").split("-g")[1])
        B = blocks(item)
        verify(B, 10, 6, 5, b, G[g], False)
        require(g not in found, "repeat ID")
        found[g] = B
    require(set(found) == (EARLY if b == 12 else set(G) - NO - OPEN), "old list")
    return found


def base(g):
    return 84 if g == 38 else 66 if g == 39 else 48 if g in NO else 30


def instances(G):
    for g, D in G[10, 6].items():
        b = base(g)
        yield f"10-6-5-{b}-g{g}", (10, 6, 5, b, D)
    for v, q, k, b in OTHER:
        for g, D in G[v, q].items():
            yield f"{v}-{q}-{k}-{b}-g{g}", (v, q, k, b, D)
    for (v, k), b in PERIOD.items():
        require(
            all((h * k) % v or ((h * k // v) * (k - 1)) % (v - 1) for h in range(1, b)),
            "period",
        )
        yield f"bibd-{v}-{k}", (v, 0, k, b, zero(v))


def compare(G):
    """Compare targets.json and our claims about the catalogue with its files."""
    for s in SIZES:
        require(catalogue(*s) == G[s], "targets differ from the catalogue", s)
    print("source: 94 target matrices and their numbers agree")
    old = archive(12, G[10, 6])
    new = early()
    require(
        all({*map(tuple, old[g])} == {*map(tuple, new[g])} for g in EARLY),
        "12-block designs",
    )
    print("source: the 8 designs at 12 blocks agree")
    require(len(archive(30, G[10, 6])) == 67, "30-block designs")
    print("source: the 67 archived designs at 30 blocks OK")
    for v, q, k, b in OTHER:
        xml = readxml(f"v{v}-q{q}-k{k}-b{b}-ext1.igm")
        require(
            not len(xml.find("designs"))
            and any(
                f"({v},{q},{k},{b})" in x.text and "No design" in x.text
                for x in xml.findall("info/note")
            ),
            "row no longer empty",
            v,
            q,
            k,
            b,
        )
    print("source: 7 rows still marked No design")


def load(name):
    return json.loads((ROOT / "cert" / (name + ".json")).read_text())


def canonical(D):
    """Minimal upper triangle in row-major order, over all labellings."""

    def visit(cells):
        if not cells:
            return ()
        best = None
        for i in cells[0]:
            # Vertices interchangeable by a single transposition
            if any(
                all(D[i][k] == D[j][k] for k in range(len(D)) if k != i and k != j)
                for j in cells[0]
                if j < i
            ):
                continue
            rest = []
            for cell in cells:
                buckets = {}
                for j in cell:
                    if j != i:
                        buckets.setdefault(D[i][j], []).append(j)
                rest.extend(buckets[x] for x in sorted(buckets))
            head = tuple(D[i][j] for c in rest for j in c)
            if best is None or head <= best[: len(head)]:
                w = head + visit(rest)
                if best is None or w < best:
                    best = w
        return best

    return visit([range(len(D))])


def characteristic(D):
    # Faddeev-LeVerrier, monic descending
    n = len(D)
    X = [[int(i == j) for j in range(n)] for i in range(n)]
    p = [1]
    for k in range(1, n + 1):
        X = [[sum(x * y for x, y in zip(row, col)) for col in zip(*X)] for row in D]
        c, r = divmod(-sum(X[i][i] for i in range(n)), k)
        require(not r, "charpoly")
        p.append(c)
        for i in range(n):
            X[i][i] += c
    return p


def divide(p, f):
    rem = p[:]
    ans = []
    while len(rem) >= len(f):
        a = rem[0]
        ans.append(a)
        for i, x in enumerate(f):
            rem[i] -= a * x
        rem.pop(0)
    require(not any(rem), "factor", p, f)
    return ans


def spectral(G):
    for (v, q), catalog in G.items():
        a, d = (26, 15) if v == 12 else (1, 1)
        candidates = window(v, q, a, d)
        codes = {canonical(D) for D in candidates}
        require(
            len(codes) == len(catalog)
            and codes == {canonical(D) for D in catalog.values()},
            "coverage",
        )
        for D in catalog.values():
            p = divide(characteristic(D), [1, -q])
            if v == 12:
                h = divide(divide(p, [1, 0, -3]), [1, 0, -3])
                # Nonnegative coefficients after x=y+17/10
                n = len(h) - 1
                require(
                    all(
                        sum(
                            h[i] * comb(n - i, j) * 17 ** (n - i - j) * 10**i
                            for i in range(n - j + 1)
                        )
                        >= 0
                        for j in range(n + 1)
                    ),
                    h,
                )
            else:
                divide(p, [1, -1])
        print(
            "exact spectrum and coverage",
            v,
            q,
            len(candidates),
            "representatives",
            len(codes),
            "classes",
        )


def slack(D, b):
    r = b // 2
    lam = (4 * r - 6) // 9
    return min(
        (
            sum(lam + D[i][j] for i, j in combinations(T, 2))
            - a * (r * s - b * (a + 1) // 2),
            T,
        )
        for s in range(2, 6)
        for a in [s // 2]
        for T in combinations(range(10), s)
    )


def ten(G):
    for g, B in early().items():
        verify(B, 10, 6, 5, 12, G[g])
    for b in (12, 30, 48, 66, 84):
        allowed = {g for g, D in G.items() if slack(D, b)[0] >= 0}
        if b == 12:
            require(EARLY <= allowed, "early bound")
            print("b=12 residual row tests", sorted(allowed - EARLY))
            for g in allowed - EARLY:
                require(not possible(G[g]), "additional solution", g)
            allowed = EARLY
        else:
            require(allowed == {g for g in G if base(g) <= b}, "threshold")
        print("b", b, "realizable", len(allowed))
    for g in sorted(NO):
        score, T = slack(G[g], 30)
        require(len(T) == 5 and score < 0, "witness")
        print("G", g, T, 60 + score)


def earlier(G):
    for v, q, k, b in OTHER:
        for h in range(1, b):
            if h * k % v:
                continue
            r = h * k // v
            l, res = divmod(r * (k - 1), v - 1)
            if res != q:
                continue
            for g, D in G[v, q].items():
                size = 6 if (v, q) == (14, 3) else 5
                a = r * size // h
                total = sum(l + D[i][j] for i, j in combinations(range(size), 2))
                needed = a * r * size - h * comb(a + 1, 2)
                require(total < needed, "earlier", v, q, k, h, g)
                print("earlier", v, q, k, h, g, "pairs", total, "<", needed)


def verify_initial(G):
    expected = {(10, 6, 5, 30, g) for g in OPEN} | {(*t, 1) for t in OTHER}
    for path in sorted((ROOT / "initial/cert").glob("*.json")):
        t = json.loads(path.read_text())
        v, q, k, b, g = [t[s] for s in ("v", "q", "k", "b", "graph")]
        if v == 10 or (v, q, k, b) in OTHER:
            require((v, q, k, b, g) in expected, "initial name")
            expected.remove((v, q, k, b, g))
            verify(t["blocks"], v, q, k, b, G[v, q][g])
    require(not expected, "missing initial")


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--source"]), "the only option is --source")
    G = targets()
    verify_initial(G)
    print("20 original witnesses OK")
    cases = dict(instances(G))
    require(set(cases) == {p.stem for p in (ROOT / "cert").glob("*.json")}, "inventory")
    for name, t in cases.items():
        hist = verify(load(name), *t)
        v, q, k, b, D = t
        if q:
            # t < (2v-q)/(v-1) rules out all nonbinary or unequal competitors.
            require(
                26 * (v - 1) < 15 * (2 * v - q) if v == 12 else v - 1 < 2 * v - q,
                "strict bound",
            )
            if v == 10 and b == 30 and t[-1] in [G[10, 6][g] for g in OPEN]:
                g = int(name.split("-g")[1])
                require(
                    set(hist) == (set(range(6, 9)) if g <= 36 else set(range(5, 9))),
                    name,
                )
            if v == 12 and name.endswith("g1"):
                require(
                    all(
                        D[i][j] == int((i - j) % 12 in (1, 11))
                        for i in range(12)
                        for j in range(12)
                    ),
                    "cycle",
                )
        if t[0] != 10 or t[3] != 30:
            print(name, hist)
    print(len(cases), "simple designs OK")
    ten(G[10, 6])
    earlier(G)
    spectral(G)
    from indexdata import index

    require(
        (ROOT / "catalogue.csv").read_text() == index(G, EARLY, base, OTHER, PERIOD),
        "catalogue index",
    )
    print("catalogue index OK")
    if sys.argv[1:]:
        compare(G)
