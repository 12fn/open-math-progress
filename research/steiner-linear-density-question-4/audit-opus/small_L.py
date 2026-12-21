"""L(v) for small v by CP-SAT exact cover (audit-opus).
L(v) = max l such that the pairs of {0..v-1} can be exactly covered by triples
a<b<c with c-a >= l (the point order is WLOG the identity).
"""
import sys
from itertools import combinations
from ortools.sat.python import cp_model


def feasible(v, l, tlimit):
    T = [t for t in combinations(range(v), 3) if t[2] - t[0] >= l]
    md = cp_model.CpModel()
    x = [md.NewBoolVar('') for _ in T]
    cover = {}
    for idx, (a, b, c) in enumerate(T):
        for pr in ((a, b), (a, c), (b, c)):
            cover.setdefault(pr, []).append(x[idx])
    for pr in combinations(range(v), 2):
        if pr not in cover:
            return False, 'trivially'
        md.AddExactlyOne(cover[pr])
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = tlimit
    s.parameters.num_workers = 2
    st = s.Solve(md)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        blocks = [T[i] for i in range(len(T)) if s.Value(x[i])]
        # verify
        seen = set()
        for (a, b, c) in blocks:
            assert c - a >= l
            for pr in ((a, b), (a, c), (b, c)):
                assert pr not in seen; seen.add(pr)
        assert len(seen) == v * (v - 1) // 2
        return True, 'verified'
    if st == cp_model.INFEASIBLE:
        return False, 'proved'
    return None, 'timeout'


if __name__ == '__main__':
    tl = float(sys.argv[1]) if len(sys.argv) > 1 else 120
    for v in [7, 9, 13, 15, 19, 21, 25, 27]:
        best = None; note = ''
        l = max(2, int(0.25 * v))
        while True:
            ok, how = feasible(v, l, tl)
            if ok:
                best = l; l += 1; continue
            note = f'l={l}: {how}'
            break
        print(f'v={v} L>= {best} ({note}); (v+2)/3={(v+2)/3:.2f} alpha*v={0.2944*v:.2f}',
              flush=True)
