"""Proof that no family F of 3-subsets of [n], n = 8..12, has |F| - c_1 = alpha (Section 5). Integers only.
At least two components of such an F have an edge. A node of the search is a list of edges e_1, ..., e_r in r different
components C_1, ..., C_r, where C_1 is a largest one. Every other set of F lies in some C_i, and then it meets the sets
of all e_j with j != i, or in none of them, and then it meets the sets of all e_j.
  "a": the linear program below has a value less than alpha.
  "b": its value is less than alpha if the sets outside C_1, ..., C_r have no edge among them. The other families have
       an edge there, so all these edges, up to symmetry, are added one at a time.
Program: 0/1 variables x_i(v) for "v in C_i" and z(v) for "v in F, outside", with
  sum_i x_i(v) + z(v) <= 1,   two disjoint sets do not get different labels,   |C_i| <= |C_1|,
and |F| - c_1 = sum of all variables except the x_1(v) is to be maximised.
k3.json holds the multipliers, as integers over 5040. For each of them the bound of weak duality is computed here."""
import json
import os
import sys
from itertools import combinations, permutations, product
from math import comb

K, UNIT = 3, 5040


def program(S, edges, closed):
    """rows (indices of the variables, right side) and the objective; closed: no edge among the outside sets"""
    r = len(edges)
    cand = [[v for v in S if all(v & a and v & b for j, (a, b) in enumerate(edges) if j != i)] for i in range(r)]
    cand.append([v for v in S if all(v & a and v & b for a, b in edges)])
    idx = {}
    for i, c in enumerate(cand):
        for v in c:
            idx[i, v] = len(idx)
    U = sorted({v for c in cand for v in c})
    rows = [([(idx[i, v], 1) for i in range(r + 1) if (i, v) in idx], 1) for v in U]
    for v in U:
        for w in U:
            if v & w:
                continue
            for i in range(r + 1):
                if (i, v) in idx and (i < r or closed):
                    row = [(idx[i, v], 1)] + [(idx[j, w], 1) for j in range(r + 1) if (j, w) in idx and (j != i or i == r)]
                    if len(row) > 1:
                        rows.append((row, 1))
    for i in range(1, r):
        rows.append(([(idx[i, v], 1) for v in cand[i]] + [(idx[0, v], -1) for v in cand[0]], 0))
    goal = [0] * len(idx)
    for (i, v), t in idx.items():
        goal[t] = int(i > 0)
    fixed = [idx[i, v] for i, e in enumerate(edges) for v in e]      # these sets are in F by assumption
    return rows, goal, fixed


def fix(rows, low, high):
    """if a variable of a row 'sum <= 1' is 1, the others are 0; False if two of them are 1"""
    for row, b in rows:
        if b == 1:
            ones = sum(low[j] for j, _ in row)
            if ones > 1:
                return False
            if ones == 1:
                for j, _ in row:
                    if not low[j]:
                        high[j] = 0
    return True


def dual(rows, goal, low, high, y):
    """UNIT times the bound of weak duality from the multipliers y >= 0"""
    rest, total = [UNIT * g for g in goal], 0
    for q, m in y:
        assert m >= 0 and isinstance(m, int)
        total += m * rows[q][1]
        for j, a in rows[q][0]:
            rest[j] -= m * a
    return total + sum(d * (h if d > 0 else l) for d, l, h in zip(rest, low, high))


def bounds(P):
    low, high = [0] * len(P[1]), [1] * len(P[1])
    for j in P[2]:
        low[j] = 1
    return low, high


def canon(edges, n):
    """k-sets are determined, up to a permutation of [n], by the multiset of the membership vectors of the points.
    Also allowed: exchange the ends of an edge, permute the components 2..r"""
    best = None
    for pi in permutations(range(1, len(edges))):
        for sw in product((0, 1), repeat=len(edges)):
            seq = [e[s ^ t] for e, s in zip([edges[0]] + [edges[i] for i in pi], sw) for t in (0, 1)]
            key = tuple(sorted(sum((v >> t & 1) << i for i, v in enumerate(seq)) for t in range(n)))
            if best is None or key < best:
                best = key
    return best


def further(S, edges, n):
    T = [v for v in S if all(v & a and v & b for a, b in edges)]
    out = {}
    for v, w in combinations(T, 2):
        if not v & w:
            out.setdefault(canon(edges + [(v, w)], n), edges + [(v, w)])
    return list(out.values())


def verify(n, tree):
    al, count = comb(n - 1, K - 1), [0, 0]
    S = [sum(1 << i for i in c) for c in combinations(range(n), K)]

    def small(P, y):
        low, high = bounds(P)
        assert fix(P[0], low, high)
        count[1] += 1
        assert dual(P[0], P[1], low, high, y) < UNIT * al

    def node(edges, t):
        count[0] += 1
        small(program(S, edges, t[0] == "b"), t[1])
        if t[0] == "b":
            new = further(S, edges, n)
            assert len(new) == len(t[2])
            for e, u in zip(new, t[2]):
                node(e, u)
        else:
            assert t[0] == "a"

    first = ((1 << K) - 1, ((1 << K) - 1) << K)
    start = further(S, [first], n)
    assert len(start) == len(tree) == 3
    for e, t in zip(start, tree):
        node(e, t)
    return al, count


if __name__ == "__main__":
    data = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "k3.json")))
    for n in range(8, 13):
        al, (nodes, bounds_) = verify(n, data[str(n)])
        print(f"k=3 n={n}: alpha={al}, {nodes} lists of edges, {bounds_} dual bounds, all below alpha. PROVED")
        sys.stdout.flush()
