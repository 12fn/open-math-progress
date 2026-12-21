#!/usr/bin/env python3
"""Exact witness verifier. Only Python's standard library is needed."""
from fractions import Fraction as F
from pathlib import Path
import sys

N, S, B, T = 128, 10**10, 65, 330000
V = range(N)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def graph():
    # Direct description by edge set. The two marked roots are 62 and 125.
    edges = [(0, 1), (0, 2), (0, 65)]
    for first, root in [(2, 62), (65, 125)]:
        edges += [(i, i+1) for i in range(first, root)]
        edges += [(root, root+1), (root, root+2), (root+1, root+2)]
    nb = [set() for _ in V]
    for u, v in edges:
        require(u != v and u not in nb[v], "non-simple")
        nb[v].add(u)
        nb[u].add(v)
    require(all(any(j < i for j in nb[i]) for i in V if i), "disconnected")
    require(all(len(a) in {1, 2, 3} for a in nb), "degree")
    return nb


def verify(nb, h, bd):
    name = "Bd" if bd else "dB"
    d = list(map(len, nb))
    w = [6//x if bd else x for x in d]
    W = sum(w)
    # q[v][u] is the neutral rate at which v copies u.
    q = [[(6//d[u if bd else v] if u in nb[v] else 0) for u in V] for v in V]
    rates = list(map(sum, q))
    residuals = []
    for i in V:
        require(h[i][i] == 0, f"{name} diagonal {i}")
        require(sum(h[i]) <= B*S*w[i], f"{name} row bound {i}")
        for j in V:
            require(h[i][j] == h[j][i] >= 0, f"{name} symmetry or sign {i},{j}")
            require(w[i]*q[i][j] == w[j]*q[j][i], "balance")
            if i == j:
                continue
            if bd:
                source = F(w[j]*q[j][i])
            else:
                source = sum(F(w[k]*q[k][i]*q[k][j], 6) for k in nb[i] & nb[j])
            incoming = (sum(q[k][i]*h[k][j] for k in nb[i])
                        + sum(q[k][j]*h[i][k] for k in nb[j]))
            delta = S*source + incoming - (rates[i]+rates[j])*h[i][j]
            require(delta > 0, f"{name} drift {i},{j}")
            residuals.append(delta)
    gain = F(sum(map(sum, h)), S*N*W)
    baseline = F(N-(1 if bd else 2), 2*N)
    # After multiplication by the two positive denominators, the
    # difference is decreasing and affine. Test its right endpoint.
    margin = gain*(1-F(N, 2*T)) - baseline*(1+F(B+1, T))
    require(margin > 0, f"{name} comparison")
    print(f"{name} W={W}  residuals [{min(residuals)},{max(residuals)}]")
    print(f"  slope >= {gain}  excess >= {gain-baseline}  endpoint margin {margin}")


def main():
    require(len(sys.argv) <= 2, "usage: python3 check.py [certificate]")
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).parent/"cert/H.txt"
    rows = [list(map(int, s.split())) for s in path.read_text("ascii").splitlines()]
    require(len(rows) == 2*N and all(len(row) == N for row in rows), "shape")
    nb = graph()
    verify(nb, rows[:N], True)
    verify(nb, rows[N:], False)
    print(f"PASS for 0 < r-1 <= 1/{T}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit("REJECT " + str(exc))
