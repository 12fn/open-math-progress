"""Fixed population sizes: P_M/P_U < 2^(p(L-1)) for every mutation rate 0 < u < 1.

p = 1 for haplotypes, p = 2 for genotypes. Standard library only. Written from
the verbal model in Section 2 of the paper; it shares no code with the
referee's engine.py.

Idea. Let g_X(q) = P_X / q^(2pL), with q = 1-u. This is the match probability
given that no sampled copy is a new mutant. It does not decrease when q grows.
So on a <= q <= b the ratio is at most g_M(b)/g_U(a). A finite chain
0 = q_0 < q_1 < ... < q_r = 1 with g_M(q_(i+1)) < 2^(p(L-1)) g_U(q_i) is a proof.

Floating point only proposes the chain and approximate solutions. What is
proved is checked in exact fractions: if y >= Phi(y) for the increasing
contraction Phi of the recursion, then y is at least its fixed point, and the
same with <=.

usage: fixed_population.py [quick]    (the full run takes about one minute)
"""
import sys
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import prod

# A state is a tuple of loci. A locus is a tuple of blocks. A block is a tuple
# of at least two different gametes whose alleles at this locus must all agree.
DONE = ()


def rename(state):
    name = {}
    return tuple(tuple(tuple(name.setdefault(g, len(name)) for g in b) for b in l) for l in state)


@lru_cache(None)
def normal(state):
    """A representative up to the order of loci, of blocks and of gametes in a block."""
    def orders(locus):
        for bs in permutations(locus):
            yield from product(*(permutations(b) for b in bs))
    shape = lambda l: sorted(map(len, l))
    loci = sorted(state, key=lambda l: (len(l), shape(l)))
    best = None
    for perm in permutations(loci):
        if [shape(l) for l in perm] != [shape(l) for l in loci]:
            continue
        for choice in product(*(list(orders(l)) for l in perm)):
            r = rename(choice)
            if best is None or r < best:
                best = r
    return best


def after(state, parent):
    """Requirements one generation earlier. parent[(gamete, locus)] is the gamete copied."""
    loci = []
    for j, locus in enumerate(state):
        blocks = []
        for b in locus:
            new = {parent[g, j] for g in b}
            for c in [c for c in blocks if c & new]:     # a shared ancestor joins two blocks
                blocks.remove(c)
                new |= c
            blocks.append(new)
        blocks = [tuple(sorted(b)) for b in blocks if len(b) > 1]
        if blocks:
            loci.append(tuple(blocks))
    return normal(rename(tuple(loci))) if loci else DONE


def step(state, mating):
    """{earlier state: {(names used, draws made): total weight of the fair bits}}.

    U: a gamete draws two parents independently among D. If all its loci copy
    the same one, the other draw is irrelevant and is not listed.
    M: a gamete draws one couple among N. The two members always differ.
    """
    loci = defaultdict(list)
    for j, l in enumerate(state):
        for b in l:
            for g in b:
                loci[g].append(j)
    partial = {((), 0, 0): F(1)}      # (parents chosen so far, names used, draws made)
    lines = []
    for g in sorted(loci):
        js = loci[g]
        lines += [(g, j) for j in js]
        new = defaultdict(F)
        for bits in product((0, 1), repeat=len(js)):
            sides = sorted(set(bits))
            for (par, k, n), w in partial.items():
                w = w/2**len(js)
                if mating == 'M':
                    for c in range(k+1):
                        new[par+tuple((c, b) for b in bits), max(k, c+1), n+1] += w
                else:
                    for d in product(range(k+len(sides)), repeat=len(sides)):
                        m = k
                        for x in d:              # a new name must be the next unused one
                            if x > m:
                                break
                            m = max(m, x+1)
                        else:
                            at = dict(zip(sides, d))
                            new[par+tuple(at[b] for b in bits), m, n+len(sides)] += w
        partial = new
    out = defaultdict(lambda: defaultdict(F))
    for (par, k, n), w in partial.items():
        out[after(state, dict(zip(lines, par)))][k, n] += w
    return out


class Model:
    """The closed set of states reached from the match event. Population size is put in later."""
    def __init__(self, p, L):
        self.p, self.L, self.bound = p, L, 2**(p*(L-1))
        if p == 1:
            event = {normal((((0, 1),),)*L): 1}
        else:
            # At one locus: 1[straight] + 1[crossed] - 1[both]. Multiply over the loci.
            one = [(((0, 2), (1, 3)), 1), (((0, 3), (1, 2)), 1), (((0, 1, 2, 3),), -1)]
            event = defaultdict(int)
            for c in product(one, repeat=L):
                event[normal(rename(tuple(l for l, _ in c)))] += prod(s for _, s in c)
        self.event = {s: c for s, c in event.items() if c}
        self.rows = {}
        for mating in 'UM':
            rows, todo = {}, list(self.event)
            while todo:
                s = todo.pop()
                if s not in rows:
                    rows[s] = step(s, mating)
                    todo += [t for t in rows[s] if t != DONE]
            self.rows[mating] = rows


class Population:
    def __init__(self, model, mating, N):
        self.size, self.m = 2*model.p*model.L, model
        names = 2*N if mating == 'U' else N
        rows = model.rows[mating]
        self.states = list(rows)
        ix = {s: i for i, s in enumerate(self.states)}
        self.e = [sum(len(b) for l in s for b in l) for s in self.states]
        self.t, self.c = [], []
        for s in self.states:
            r = {t: sum(w*F(prod(names-i for i in range(k)), names**n) for (k, n), w in kn.items())
                 for t, kn in rows[s].items()}
            if sum(r.values()) != 1:
                raise SystemExit('FAIL: probabilities do not sum to one')
            self.c.append(r.pop(DONE, F(0)))
            self.t.append([(ix[t], w) for t, w in r.items() if w])
        self.tf = [[(i, float(w)) for i, w in r] for r in self.t]
        self.cf = [float(c) for c in self.c]
        self.event = [(ix[s], c) for s, c in model.event.items()]

    def solve(self, q, slack=0.0):
        """Float solution of h = (1+slack)(T q^e h + c), where P = q^e h."""
        n = len(self.states)
        a = [[0.0]*n+[(1+slack)*c] for c in self.cf]
        for i, r in enumerate(self.tf):
            a[i][i] = 1.0
            for j, w in r:
                a[i][j] -= (1+slack)*w*q**self.e[j]
        for i in range(n):                       # diagonally dominant, no pivoting needed
            row, d = a[i], a[i][i]
            for k in range(i+1, n):
                f = a[k][i]/d
                if f:
                    rk = a[k]
                    for j in range(i, n+1):
                        if row[j]:
                            rk[j] -= f*row[j]
        h = [0.0]*n
        for i in range(n-1, -1, -1):
            h[i] = (a[i][n]-sum(a[i][j]*h[j] for j in range(i+1, n)))/a[i][i]
        return h

    def approx(self, q):
        h = self.solve(q)
        return sum(c*h[i] for i, c in self.event)

    def bounds(self, q):
        """Proved lower and upper bounds for g(q), q an exact fraction."""
        if q == 0:
            v = sum(c*self.c[i] for i, c in self.event)
            return v, v
        if q == 1:
            return F(1), F(1)
        power = [q**e for e in self.e]
        res = []
        for slack in (-1e-11, 1e-11):
            h = [F(x) for x in self.solve(float(q), slack)]
            for i, r in enumerate(self.t):
                phi = self.c[i]+sum(w*power[j]*h[j] for j, w in r)
                if (h[i] < phi) if slack > 0 else (h[i] > phi):
                    raise SystemExit('FAIL: not a one-sided solution')
            res.append(h)
        lo, hi = res
        return (sum(c*(lo if c > 0 else hi)[i] for i, c in self.event),
                sum(c*(hi if c > 0 else lo)[i] for i, c in self.event))


def certify(model, N, bound=None):
    """Return the number of steps of a verified chain from q=0 to q=1."""
    B = bound or model.bound
    U, M = Population(model, 'U', N), Population(model, 'M', N)
    a, steps = F(0), 0
    while a < 1:
        low = U.bounds(a)[0]
        room = B*float(low)*(1-1e-7)
        if 1 < room:
            b = F(1)
        else:
            x, y = float(a), 1.0
            for _ in range(30):
                mid = (x+y)/2
                x, y = (mid, y) if M.approx(mid) < room else (x, mid)
            k = 4
            while F(int(x*10**k), 10**k)-a < F(9, 10)*(F(x)-a) and k < 12:
                k += 1
            b = F(int(x*10**k), 10**k)
        if not b > a or not M.bounds(b)[1] < B*low:
            return None
        a, steps = b, steps+1
    return steps


def require(ok, text):
    if not ok:
        raise SystemExit('FAIL: '+text)
    print('ok  ', text, flush=True)


def check_model(models):
    """Compare with the paper's Table 2 (u = 0.01, N = 10000) and with equation (2) of proof.md."""
    N, q = 10000, 0.99
    for p, printed in ((1, (3.6058, 6.2113)), (2, (7.0176, 19.858))):
        got = []
        for X in 'UM':
            two = Population(models[p, 2], X, N).approx(q)*q**(4*p)
            one = Population(models[p, 1], X, N).approx(q)*q**(2*p)
            got.append(two/one**2)
        # The last printed digit may differ by one: 19.857 here, 19.858 in the paper.
        require(all(abs(g/t-1) < 1e-4 for g, t in zip(got, printed)),
                f'Table 2, {NAME[p]}, L=2: {got[0]:.5g} and {got[1]:.5g}, printed {printed[0]} and {printed[1]}')
    limit = lambda p, L, N: (Population(models[p, L], 'M', N).bounds(F(0))[0]
                             / Population(models[p, L], 'U', N).bounds(F(0))[0])
    good = True
    for N in (1, 2, 3, 10000):
        d = 2*N
        for L in (2, 3):
            z = 2**(L-1)
            good = good and limit(1, L, N) == F(z)/(1+F(3*(z-1), d)+F((z-1)*(z-2), d*d))
        if N > 1:
            good = good and limit(2, 2, N) == F(2*d**3*(4*d+1), 2*d**4+11*d**3+28*d**2-30*d+5)
    require(good, 'limits as u -> 1: equal to the exact formulas in proof.md')


NAME = {1: 'haplotypes', 2: 'genotypes'}
if __name__ == '__main__':
    quick = sys.argv[1:] == ['quick']
    models = {key: Model(*key) for key in [(1, 1), (2, 1), (1, 2), (1, 3), (2, 2)]+[(1, 4)]*(not quick)}
    check_model(models)
    cases = [(1, 3, [1, 2, 3, 10, 10000] if quick else [*range(1, 201), 10000, 100000]),
             (2, 2, [2, 3, 10, 10000] if quick else [2, 3, 4, 5, 10, 100, 10000]),
             (1, 4, [] if quick else [2, 10])]
    for p, L, sizes in cases:
        steps = {}
        for N in sizes:
            steps[N] = certify(models[p, L], N)
            if steps[N] is None:
                raise SystemExit(f'FAIL: no chain for {NAME[p]}, L={L}, N={N}')
        if sizes:
            names = 'every N from 1 to 200, 10000, 100000' if len(sizes) > 100 else 'N = '+', '.join(map(str, sizes))
            print(f'ok   {NAME[p]}, L={L}: ratio < {2**(p*(L-1))} for all 0 < u < 1, {names}. '
                  f'Longest chain: {max(steps.values())} steps', flush=True)
    require(certify(models[1, 3], 10000, F(3998, 1000)) is None, 'control: the false bound 3.998 is not certified')
    print('PASS fixed populations'+(' (quick)' if quick else ''))
