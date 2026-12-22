"""The deletion example that follows from Fieux and Jouve, "A hierarchy of
dismantlings in graphs" (arXiv:1902.04508v2), Figure 6 and Remark 16.

G is their graph DH on 17 vertices, whose triangles form a dunce hat. H is G
with their extra vertex 1', written p here. Let K and D be the complexes of
complete subgraphs of H and G. We check that D is K without p, that K and the
link of p collapse to a point, and that no face of D is free. So the code of
all nonempty faces of K except {p} is locally great, and deleting p gives a
code that is not. Standard library only.
"""


def graph(with_p):
    adj = {}

    def edge(a, b):
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)

    rim = "abcdefghijkl"
    for i, a in enumerate(rim):
        edge(a, rim[(i + 1) % 12])
        edge(a, "z")
    for v, row in {"1": "23jhibaldef", "2": "14bhj", "3": "14dfl",
                   "4": "23bcdfghjkl"}.items():
        for w in row:
            edge(v, w)
    if with_p:
        for w in "12jih":
            edge("p", w)
    return adj


def cliques(adj):
    level = {frozenset([v]) for v in adj}
    out = set()
    while level:
        out |= level
        level = {c | {v} for c in level for v in adj if v not in c and c <= adj[v]}
    return out


def above(faces, a):
    return [b for b in faces if a < b]


def counts(faces):
    return tuple(sum(len(f) == k for f in faces) for k in range(1, 5))


def key(f):
    return len(f), "".join(sorted(f))


def collapses(faces, start=()):
    """Remove the listed pairs, then the first free face each time.

    True means that a legal sequence down to one vertex was found.
    """
    left = set(faces)
    for a, b in start:
        a, b = frozenset(a), frozenset(b)
        assert a in left and above(left, a) == [b] and len(b) == len(a) + 1
        left -= {a, b}
    while len(left) > 1:
        for a in sorted(left, key=key):
            up = above(left, a)
            if len(up) == 1:
                assert len(up[0]) == len(a) + 1
                left -= {a, up[0]}
                break
        else:
            return False
    return True


D, K = cliques(graph(False)), cliques(graph(True))
assert counts(D) == (17, 52, 36, 0) and counts(K) == (18, 57, 44, 4)
assert {f for f in K if "p" not in f} == D
assert all(len(above(D, a)) != 1 for a in D), "D has a free face"
link = {f - {"p"} for f in K if "p" in f and len(f) > 1}
assert all(f | {"1"} in link for f in link), "the link of p is a cone from 1"
assert collapses(link)
first = [("1hi", "1hip"), ("1hp", "12hp"), ("12p", "12jp"), ("1jp", "1ijp")]
assert collapses(K, first)
print(f"PASS graph example: {len(K)} faces on 18 vertices collapse, "
      f"{len(D)} faces on 17 vertices have no free face")
