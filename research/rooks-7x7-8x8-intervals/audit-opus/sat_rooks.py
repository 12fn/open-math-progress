#!/usr/bin/env python3
"""Independent SAT audit of Friedman Nov 2011 rook cells, interval I=[0,b].

Model (blocking): a vacancy's attack count = number of its 4 axial rays that
contain at least one rook (the nearest rook on a ray attacks, farther ones are
blocked). Balanced: N_0 = ... = N_b = t > 0, and no vacancy has count > b.
Then #rooks = n^2 - (b+1) t, so the min #rooks = n^2 - (b+1) * max feasible t.
For each (n,b) and every t in 1..floor(n^2/(b+1)) we solve one SAT instance.
No symmetry breaking, no derived lemmas.

--noblock: alternative convention where a vacancy is attacked by every rook
in its row and column (count = #rooks in row + #rooks in column).
"""
import itertools, sys
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153


def attacks_block(board, n):
    out = {}
    for i in range(n):
        for j in range(n):
            if board[i][j]:
                continue
            c = 0
            for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                a, b = i + di, j + dj
                while 0 <= a < n and 0 <= b < n:
                    if board[a][b]:
                        c += 1
                        break
                    a += di; b += dj
            out[i, j] = c
    return out


def attacks_noblock(board, n):
    return {(i, j): sum(board[i]) + sum(board[a][j] for a in range(n))
            for i in range(n) for j in range(n) if not board[i][j]}


def hist(att, top):
    h = [0] * (top + 1)
    for v in att.values():
        h[v] += 1
    return h


def build(n, b, t, block):
    pool = IDPool()
    X = lambda i, j: pool.id(('x', i, j))
    Y = lambda i, j, k: pool.id(('y', i, j, k))
    cnf = CNF()
    maxc = 4 if block else 2 * (n - 1)
    for i in range(n):
        for j in range(n):
            x = X(i, j)
            for k in range(maxc + 1):
                cnf.append([-x, -Y(i, j, k)])
            if block:
                rays = []
                for di, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    sq = []
                    a, c = i + di, j + dj
                    while 0 <= a < n and 0 <= c < n:
                        sq.append(X(a, c)); a += di; c += dj
                    r = pool.id(('r', i, j, di, dj))
                    if sq:
                        cnf.append([-r] + sq)
                        for s in sq:
                            cnf.append([-s, r])
                    else:
                        cnf.append([-r])
                    rays.append(r)
                inputs = rays
            else:
                inputs = [X(i, c) for c in range(n) if c != j] + \
                         [X(a, j) for a in range(n) if a != i]
            # exact count indicator via sequential unary counter s[p][q] <=> sum(inputs[:p]) >= q
            if block:
                for combo in itertools.product((0, 1), repeat=4):
                    lits = [(-v if bit else v) for v, bit in zip(inputs, combo)]
                    k = sum(combo)
                    cnf.append([x] + lits + [Y(i, j, k)])
                    for kk in range(maxc + 1):
                        if kk != k:
                            cnf.append(lits + [-Y(i, j, kk)])
            else:
                m = len(inputs)
                S = lambda p, q: pool.id(('s', i, j, p, q))
                # S(p,q): exactly-defined (both directions)
                for p in range(m + 1):
                    for q in range(m + 2):
                        v = S(p, q)
                        if q == 0:
                            cnf.append([v])
                        elif q > p:
                            cnf.append([-v])
                        else:
                            a, bb, xin = S(p - 1, q), S(p - 1, q - 1), inputs[p - 1]
                            # v <=> a or (bb and xin)
                            cnf.append([-a, v]); cnf.append([-bb, -xin, v])
                            cnf.append([-v, a, bb]); cnf.append([-v, a, xin])
                for k in range(maxc + 1):
                    ge, gt = S(m, k), S(m, k + 1)
                    y = Y(i, j, k)
                    cnf.append([-y, ge]); cnf.append([-y, -gt])
                    cnf.append([x, -ge, gt, y])
    for k in range(maxc + 1):
        ys = [Y(i, j, k) for i in range(n) for j in range(n)]
        if k <= b:
            enc = CardEnc.equals(lits=ys, bound=t, vpool=pool, encoding=EncType.seqcounter)
            cnf.extend(enc.clauses)
        else:
            for y in ys:
                cnf.append([-y])
    return cnf, X


def solve(n, b, t, block):
    cnf, X = build(n, b, t, block)
    with Cadical153(bootstrap_with=cnf.clauses) as s:
        if not s.solve():
            return None
        model = set(l for l in s.get_model() if l > 0)
    board = [[X(i, j) in model for j in range(n)] for i in range(n)]
    att = (attacks_block if block else attacks_noblock)(board, n)
    h = hist(att, 4 if block else 2 * n)
    assert all(h[k] == t for k in range(b + 1)) and sum(h[b + 1:]) == 0, (h, board)
    return board


if __name__ == '__main__':
    block = '--noblock' not in sys.argv
    cells = [(7, 1), (7, 2), (7, 3), (7, 4), (8, 1), (8, 2), (8, 3), (8, 4)]
    if not block:
        cells = [(7, b) for b in range(1, 5)] + [(8, b) for b in range(1, 5)]
    for n, b in cells:
        feas = []
        for t in range(1, n * n // (b + 1) + 1):
            bd = solve(n, b, t, block)
            if bd is not None:
                feas.append((t, n * n - (b + 1) * t, bd))
        if feas:
            t, k, bd = max(feas, key=lambda z: z[0])
            print(f"n={n} b={b} feasible t={[f[0] for f in feas]} min_rooks={k}")
            for row in bd:
                print('   ' + ''.join('R' if c else '.' for c in row))
        else:
            print(f"n={n} b={b} IMPOSSIBLE (all t UNSAT)")
        sys.stdout.flush()
    if block:
        gs = [[(i in (1, 2, 5, 6)) and (j in (1, 2, 5, 6)) for j in range(8)] for i in range(8)]
        print("GS board (rows/cols 2,3,6,7 one-based) blocking histogram:",
              hist(attacks_block(gs, 8), 4), "rooks", sum(map(sum, gs)))
        print("GS board non-blocking histogram:", hist(attacks_noblock(gs, 8), 16))
