"""Independent auditor encoding (written from the problem statement, not from the folder's code).

Rules: 7x7, bishops only, at most one per square. For each VACANT square, its attack count
is the number of its four diagonal rays that contain at least one bishop (nearest bishop on
a ray attacks; pieces block, so further bishops on that ray do not). Occupied squares are
unconstrained. Each of 0..4 must occur among vacancies the same number t >= 1 of times.
Hence K + 5t = 49.

Part A (pysat, CaDiCaL): for each K in {4,9,14} (t = 9,8,7) the CNF is UNSAT; for K = 19 it is SAT
and the model is re-verified by brute-force ray walking.
Part B (OR-tools CP-SAT, separate formulation with integer sums): minimize #bishops over all t >= 1.
Part C: also reports what happens under the alternative readings (no blocking; occupied squares
counted), for the ambiguity discussion.
"""
import sys
from itertools import product
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

N = 7
SQ = [(r, c) for r in range(N) for c in range(N)]
DIRS = [(1, 1), (1, -1), (-1, 1), (-1, -1)]


def ray(r, c, d):
    out = []
    r2, c2 = r + d[0], c + d[1]
    while 0 <= r2 < N and 0 <= c2 < N:
        out.append((r2, c2))
        r2 += d[0]
        c2 += d[1]
    return out


def count_profile(occ, block=True, count_occupied=False):
    prof = [0] * 9
    for (r, c) in SQ:
        if (r, c) in occ and not count_occupied:
            continue
        a = 0
        for d in DIRS:
            if block:
                # walk until first bishop
                for s in ray(r, c, d):
                    if s in occ:
                        a += 1
                        break
            else:
                a += sum(1 for s in ray(r, c, d) if s in occ)
        prof[a] += 1
    return prof


def build_cnf(K, count_occupied=False):
    t = (49 - K) // 5 if not count_occupied else None
    pool = IDPool()
    b = {s: pool.id(('b', s)) for s in SQ}
    cnf = CNF()
    cls = {k: [] for k in range(5)}
    for s in SQ:
        rays = []
        for d in DIRS:
            sq = ray(*s, d)
            if not sq:
                continue
            e = pool.id(('e', s, d))
            # e <-> OR b[sq]
            cnf.append([-e] + [b[x] for x in sq])
            for x in sq:
                cnf.append([e, -b[x]])
            rays.append(e)
        for k in range(5):
            c = pool.id(('c', s, k))
            cls[k].append(c)
            if not count_occupied:
                cnf.append([-c, -b[s]])
            # c -> popcount(rays)=k ; (vacant & popcount=k) -> c
            for bits in product([0, 1], repeat=len(rays)):
                lits = [(-v if bit else v) for v, bit in zip(rays, bits)]  # negation of pattern
                if sum(bits) != k:
                    cnf.append([-c] + lits)
                else:
                    cnf.append([c] + lits + ([b[s]] if not count_occupied else []))
    return pool, b, cls, cnf, t


def sat_fixed_K(K):
    pool, b, cls, cnf, t = build_cnf(K)
    for k in range(5):
        enc = CardEnc.equals(lits=cls[k], bound=t, vpool=pool, encoding=EncType.seqcounter)
        cnf.extend(enc.clauses)
    enc = CardEnc.equals(lits=list(b.values()), bound=K, vpool=pool, encoding=EncType.seqcounter)
    cnf.extend(enc.clauses)
    with Solver(name='cadical153', bootstrap_with=cnf.clauses) as S:
        res = S.solve()
        model = S.get_model() if res else None
    occ = None
    if res:
        ms = set(x for x in model if x > 0)
        occ = {s for s in SQ if b[s] in ms}
    return res, occ, len(cnf.clauses), pool.top


def cpsat_min():
    from ortools.sat.python import cp_model
    m = cp_model.CpModel()
    b = {s: m.NewBoolVar(f'b{s}') for s in SQ}
    t = m.NewIntVar(1, 9, 't')
    ind = {k: [] for k in range(5)}
    for s in SQ:
        es = []
        for d in DIRS:
            sq = ray(*s, d)
            if not sq:
                continue
            e = m.NewBoolVar('')
            m.AddMaxEquality(e, [b[x] for x in sq])
            es.append(e)
        a = m.NewIntVar(0, 4, '')
        m.Add(a == sum(es))
        for k in range(5):
            z = m.NewBoolVar('')
            eqk = m.NewBoolVar('')
            m.Add(a == k).OnlyEnforceIf(eqk)
            m.Add(a != k).OnlyEnforceIf(eqk.Not())
            m.AddBoolAnd([eqk, b[s].Not()]).OnlyEnforceIf(z)
            m.AddBoolOr([eqk.Not(), b[s]]).OnlyEnforceIf(z.Not())
            ind[k].append(z)
    for k in range(5):
        m.Add(sum(ind[k]) == t)
    K = sum(b.values())
    # (K + 5t = 49 is implied; deliberately not added)
    m.Minimize(K)
    sol = cp_model.CpSolver()
    sol.parameters.num_workers = 4
    sol.parameters.max_time_in_seconds = 1200
    st = sol.Solve(m)
    occ = {s for s in SQ if sol.Value(b[s])}
    return sol.StatusName(st), sol.ObjectiveValue(), sol.BestObjectiveBound(), occ


def show(occ):
    return '\n'.join(''.join('B' if (r, c) in occ else '.' for c in range(N)) for r in range(N))


if __name__ == '__main__':
    # Sanity: the folder's witness under my own brute-force evaluator.
    W = ['B.B.BBB', '.B.B.BB', 'B....BB', 'B......', 'B.....B', 'B......', 'B.B...B']
    wocc = {(r, c) for r in range(N) for c in range(N) if W[r][c] == 'B'}
    print('witness bishops', len(wocc), 'profile(block, vacant only)', count_profile(wocc)[:5])
    print('witness profile without blocking', count_profile(wocc, block=False))
    print('witness profile counting occupied too', count_profile(wocc, count_occupied=True)[:5])
    print('== Part A: pysat/CaDiCaL fixed-K')
    for K in (4, 9, 14, 19):
        res, occ, ncl, nv = sat_fixed_K(K)
        line = f'K={K} t={(49-K)//5}: {"SAT" if res else "UNSAT"} ({nv} vars, {ncl} clauses)'
        if res:
            p = count_profile(occ)
            line += f' model re-verified profile {p[:5]} bishops {len(occ)}'
            assert len(occ) == K and p[:5] == [(49 - K) // 5] * 5
            print(line)
            print(show(occ))
        else:
            print(line)
    if '--cpsat' in sys.argv:
        print('== Part B: CP-SAT minimisation over all t>=1')
        st, obj, bnd, occ = cpsat_min()
        print('status', st, 'objective', obj, 'bound', bnd)
        p = count_profile(occ)
        print('re-verified', p[:5], len(occ))
        print(show(occ))
