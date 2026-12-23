"""Two families of legal cycles on seven agents for which RI-worst never fails although something is banned and the family is not a
hub family. They make the statements C2, C11 and C12 of ../CONJECTURES.md false at n = 7.

For each family and each object i one propositional formula says: there are two profiles, the second an improvement of the object i in
the lists of any set of other agents, and the worst core allotment of the owner i falls. Lists are restricted to the arcs of the
family, because other arcs lie in no legal cycle. Core membership is written out for every allocation from the definition: no legal
cycle, and no single agent, blocks. CaDiCaL refutes each formula, and its LRAT proof is replayed by check_lrat of
../checks/check_usable.py, so the solver is not trusted. A further formula shows that no core is empty.
Control: after one cycle is removed the formula must have a solution. The solution is read as two profiles, and ../checks/model.py
confirms from the definitions that the worst allotment falls.   usage: families7.py path/to/cadical"""
import sys, os, itertools, subprocess, tempfile
if not __debug__: sys.exit('run without -O')
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'checks'))
from check_usable import check_lrat
from model import core, is_improvement, rank
N = 7
def rot(c): k = c.index(min(c)); return tuple(c[k:] + c[:k])
def nxt(c): return {c[k - 1]: c[k] for k in range(len(c))}
read = lambda t: [tuple(map(int, w)) for w in t.split()]
Z7 = sorted({rot(tuple((x + r) % 7 for x in c)) for c in read('012 05312 0123456 0531642 0164532') for r in range(7)})
STAR = sorted(map(rot, read('''062 162 234 236 345 0162 0621 0342 0362 0623 0642 1642 2364 3645 03421 01623 03621 01642 06421 05342 03642
 06234 06423 05362 06453 15342 15362 015342 053421 016234 016423 034216 036421 015362 053621 062153 016453 045362 053642 062345 153642
 0153642 0162345 0216453 0453621 0534216 0536421 0621534 0642153''')))

def options(F):
    return [sorted({nxt(c)[v] for c in F if v in c}) + [v] for v in range(N)]
def allocations(F):
    out = []
    def go(k, z):
        if k == len(F): out.append(tuple(z)); return
        go(k + 1, z)
        if all(z[v] == v for v in F[k]):
            y = list(z)
            for a, b in nxt(F[k]).items(): y[a] = b
            go(k + 1, y)
    go(0, list(range(N))); assert len(out) == len(set(out)); return out

class Formula:
    def __init__(s, F, i):
        """before[v][a, b] and after[v][a, b]: agent v prefers a to b. Objects after v's own object are not acceptable."""
        s.F, s.i, s.O, s.cl, s.top = F, i, options(F), [], 0
        s.A = allocations(F); s.K = [nxt(c) for c in F] + [{v: v} for v in range(N)]
        s.after = [s.order(v) for v in range(N)]
        s.before = [s.order(v, s.after[v]) if v != i and i in s.O[v] else s.after[v] for v in range(N)]
    def new(s): s.top += 1; return s.top
    def order(s, v, later=None):
        d = {}
        for a, b in itertools.combinations(s.O[v], 2):
            if later and s.i not in (a, b): d[a, b] = later[a, b]           # only the place of the object i changes
            else: d[a, b] = s.new()
            d[b, a] = -d[a, b]
        for a, b, c in itertools.permutations(s.O[v], 3): s.cl.append([-d[a, b], -d[b, c], d[a, c]])
        if later: s.cl += [[-d[s.i, b], later[s.i, b]] for b in s.O[v] if b != s.i]   # and it does not go down
        return d
    def in_core(s, P, z):
        """literal that implies: nobody blocks z.  With strict lists K blocks z iff every member that K treats differently is better off"""
        t = s.new()
        for K in s.K:
            D = [v for v in K if K[v] != z[v]]
            if D: s.cl.append([-t] + [P[v][z[v], K[v]] for v in D])
        return t
    def blocked(s, P, z):
        """literals, one for each K; each implies that K blocks z"""
        out = []
        for K in s.K:
            D = [v for v in K if K[v] != z[v]]
            if D: u = s.new(); out.append(u); s.cl += [[-u, P[v][K[v], z[v]]] for v in D]
        return out
    def fall(s):
        i = s.i; W = {o: s.new() for o in s.O[i]}                             # W[o]: some allocation in the core after gives o to i
        for o in W: s.cl.append([-W[o]] + [s.in_core(s.after, z) for z in s.A if z[i] == o])
        s.cl.append(list(W.values()))
        s.cl.append([s.in_core(s.before, z) for z in s.A])                    # the core before is not empty
        for z in s.A:                                                         # and i likes everything in it better than o
            B = s.blocked(s.before, z)
            for o in W: s.cl.append([-W[o]] + B + ([s.before[i][z[i], o]] if z[i] != o else []))
        return s
    def empty(s):
        for z in s.A: s.cl.append(s.blocked(s.after, z))
        return s
    def solve(s, cad):
        """'refuted' if an LRAT proof was replayed, else the true variables"""
        with tempfile.TemporaryDirectory() as d:
            f, p = os.path.join(d, 'f.cnf'), os.path.join(d, 'p.lrat')
            with open(f, 'w') as h: h.write('p cnf %d %d\n' % (s.top, len(s.cl))); h.writelines(' '.join(map(str, c)) + ' 0\n' for c in s.cl)
            r = subprocess.run([cad, '-q', '--lrat=1', '--no-binary', f, p], capture_output=True, text=True)
            if r.returncode == 20: assert check_lrat(s.cl, p), 'the refutation is incomplete'; return 'refuted'
            assert r.returncode == 10, 'the solver failed'
            return {int(x) for l in r.stdout.splitlines() if l[:1] == 'v' for x in l[1:].split() if int(x) > 0}
    def profiles(s, true):
        val = lambda l: l in true if l > 0 else -l not in true
        def lists(P):
            r = [sorted(s.O[v], key=lambda a: sum(val(P[v][b, a]) for b in s.O[v] if b != a)) for v in range(N)]
            return [l[:l.index(v)] for v, l in enumerate(r)]
        return lists(s.before), lists(s.after)

def run(name, F, cad, legal, usable, partners):
    U = {(a, b) for c in F for a, b in nxt(c).items()}
    assert len(set(F)) == len(F) == legal and len(U) == usable and all(len(set(c)) == len(c) >= 3 for c in F)       # no swap
    pr = [sum((a, b) in U and (b, a) in U for b in range(N)) for a in range(N)]; assert pr == partners, pr
    assert all(any(h not in c for c in F) for h in range(N))                                                       # not a hub family
    for i in range(N): assert Formula(F, i).fall().solve(cad) == 'refuted', (name, i)
    assert Formula(F, 0).empty().solve(cad) == 'refuted', name
    print('%s: %d legal cycles, no swap, %d of 42 arcs usable, two-way partners of the agents %s; %d allocations; no core is empty, '
          'RI-worst never fails (8 refutations replayed)' % (name, legal, usable, pr, len(allocations(F))), flush=True)
def control(name, F, cut, cad):
    assert cut in F; G = [c for c in F if c != cut]; hit = []
    for i in range(N):
        X = Formula(G, i).fall(); r = X.solve(cad)
        if r == 'refuted': continue
        b, a = X.profiles(r); ok = lambda c: rot(tuple(c)) in G
        assert is_improvement(b, a, i); C, D = core(b, ok), core(a, ok)
        assert C and D and max(rank(a, i, z[i]) for z in D) > max(rank(b, i, z[i]) for z in C); hit.append(i)
    assert hit, name
    print('%s without %s: RI-worst fails for the objects %s, each failure confirmed from the definitions' % (name, ''.join(map(str, cut)), hit), flush=True)
if __name__ == '__main__':
    if len(sys.argv) != 2: sys.exit(__doc__)
    cad = sys.argv[1]
    run('first family', Z7, cad, 23, 21, [2] * 7); control('first family', Z7, (0, 1, 2), cad)
    run('second family', STAR, cad, 49, 23, [6, 1, 1, 1, 1, 1, 1]); control('second family', STAR, (0, 6, 2), cad)
