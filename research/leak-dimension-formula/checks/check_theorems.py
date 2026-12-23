"""Tests of the statements of proof.md by ranks modulo p = 2^61 - 1 at random points (evidence, not certificates).

usage: check_theorems.py N all SEED                every model with N compartments, up to relabelling, every leak set
       check_theorems.py N COUNT SEED              random models, every leak set
       check_theorems.py sinks COUNT SEED          random models with several sinks, up to 10 leak sets for each,
                                                   all of them missing at least two sinks
add    --altered sinks       "L keeps the dimension if and only if it meets every sink"
       --altered ones        Theorem 1 with d = (1, ..., 1) instead of (dA)_v = 0
       --altered equality    Theorem 2 as an equality, without maximality
An altered statement must fail; then the exit code is 1.  It is 3 if these models do not refute it.

Tested for every model in which each compartment has a path to an output: Theorem 1, Theorem 2, Theorem 3 (maximal models, L misses
at most one sink), Theorem 4 (several missed sinks, condition (*)), Corollary 3, Lemma 2, Lemma 3, formula (2).
For the other models: the reduction of section 1.
"""
import sys
from collections import Counter
import leaks as X
from leaks import rnd

args = sys.argv[1:]
altered = None
if len(args) >= 2 and args[-2] == '--altered':
    altered, args = args[-1], args[:-2]
if len(args) != 3 or altered not in (None, 'sinks', 'ones', 'equality'):
    sys.exit(__doc__)
kind, count, seed = args
rnd.seed(int(seed))
tally = Counter()
HARD = '  of these with two or more sinks that are not left out'
failures = {}


def check(name, ok, *info):
    tally[name] += 1
    if not ok:
        tally['FAIL ' + name] += 1
        failures.setdefault(name, info)


def random_models(n, count):
    P = [(j, i) for j in range(n) for i in range(n) if i != j]
    for _ in range(count):
        E = rnd.sample(P, rnd.randint(n - 1, min(len(P), 2 * n + 3)))
        yield n, E, sorted(rnd.sample(range(n), rnd.randint(1, 3))), sorted(rnd.sample(range(n), rnd.choice([1, 1, 2, 2, 3])))


def sink_models(count):
    """An upstream part with 1 to 4 compartments that feeds 2 to 4 sinks with 1 to 4 compartments each."""
    done = 0
    while done < count:
        u = rnd.randint(1, 4)
        q = rnd.choice([.3, .5, .8])
        E = [(j, i) for j in range(u) for i in range(u) if i != j and rnd.random() < q]
        In = set(rnd.sample(range(u), rnd.randint(1, u)))
        Out = set(rnd.sample(range(u), rnd.choice([0, 0, 1])))
        n = u
        for _ in range(rnd.randint(2, 4)):
            m = rnd.randint(1, 4)
            C = range(n, n + m)
            inner = rnd.choice([.3, .5, .8])
            E += [(j, i) for j in C for i in C if i != j and rnd.random() < inner]
            E += [(j, i) for j in range(u) for i in C if rnd.random() < .5] or [(rnd.randrange(u), n)]
            Out |= set(rnd.sample(C, min(m, rnd.choice([1, 1, 1, 2]))))
            In |= {v for v in C if rnd.random() < .15}
            n += m
        ok = set().union(*(X.reach(E, [o], back=True) for o in Out)) == set(range(n))
        if ok and len(X.sinks(n, E)) >= 2:
            done += 1
            yield n, E, sorted(In), sorted(Out)


def reduced(n, E, In, Out, L):
    """The model on the set H of compartments with a path to an output (section 1)."""
    H = sorted(X.reach(E, Out, back=True))
    ix = {v: k for k, v in enumerate(H)}
    E2 = [(ix[j], ix[i]) for j, i in E if j in ix and i in ix]
    L2 = {ix[v] for v in L if v in ix} | {ix[j] for j, i in E if j in ix and i not in ix}
    return len(H), E2, [ix[i] for i in In if i in ix], [ix[o] for o in Out], L2


def test(model, few):
    n, E, In, Out = model
    V = range(n)
    T = set(In) | set(Out)
    if len(X.reach(E, Out, back=True)) < n:
        for L in X.subsets(n):
            n2, E2, In2, Out2, L2 = reduced(n, E, In, Out, L)
            check('reduction', X.dimension(n, E, In, Out, L) == X.dimension(n2, E2, In2, Out2, L2), model, sorted(L))
        return
    A = X.generic(n, E)                                          # one generic matrix for all leak sets
    R = X.Echelon(X.differentials(n, E, In, Out, A))
    dV = len(R.rows)
    maximal = dV == len(E) + len(T)
    S = X.sinks(n, E)
    leak_sets = X.subsets(n)
    if few:
        leak_sets = [L for L in leak_sets if sum(1 for C in S if not C & L) >= 2]
        leak_sets = rnd.sample(leak_sets, min(10, len(leak_sets)))
    for L in leak_sets:
        missed = [C for C in S if not C & L]
        info = model, sorted(L)
        free = [v for v in V if v not in L]
        B = X.point(n, E, L)                                     # generic among the matrices with leak set L
        rows = X.differentials(n, E, In, Out, B)
        RB = X.Echelon(rows)
        d = X.rank_on(n, E, rows, L)
        nu = X.linkage(n, E, T, L)
        kept = d == dV
        star = X.star(E, Out, missed)
        if altered == 'sinks':
            check('altered', kept == (not missed), info)
            continue
        if altered == 'equality':
            check('altered', d == min(dV, len(E) + nu), info)
            continue
        vector = [1] * n if altered == 'ones' else X.test_vector(n, A, free)
        says = X.rank_gain(n, E, R, vector, free) == len(free)   # onto, in the dual form of Theorem 1
        if altered == 'ones':
            check('altered', says == kept, info)
            continue
        check('Theorem 1', says == kept, info)
        check('Theorem 2', d <= min(dV, len(E) + nu), info)
        sub = [[B[i][v] for v in free] for i in V if i not in T]
        check('Lemma 3', X.rank(sub) == n - len(T) - len(L) + nu, info)
        if len(missed) <= 1:
            check('Lemma 2, at most one missed sink', len(RB.rows) == dV, info)
            check('formula (2)', d == dV - len(free) + X.rank_gain(n, E, RB, [1] * n, free), info)
            if maximal:
                check('Theorem 3', d == len(E) + nu, info)
                check('Corollary 3', (d == len(E) + len(L)) == (nu == len(L)), info)
        elif star:
            check('Theorem 4, generic rank', len(RB.rows) == dV, info)
            hard = sum(1 for C in missed if len({i for j, i in E if i in C and j not in C}) > 1)
            tally[HARD] += hard > 1
            if maximal:
                check('Theorem 4, formula', d == len(E) + nu, info)
        else:
            tally['condition (*) fails'] += 1
            tally['condition (*) fails, rank of dc drops'] += len(RB.rows) != dV
            tally['condition (*) fails, maximal'] += maximal
            tally['condition (*) fails, maximal, formula fails'] += maximal and d != len(E) + nu


# the program for nu against the definition
for _ in range(3000):
    n = rnd.randint(1, 5)
    E = [(j, i) for j in range(n) for i in range(n) if i != j and rnd.random() < .35]
    T, L = set(rnd.sample(range(n), rnd.randint(1, n))), set(rnd.sample(range(n), rnd.randint(0, n)))
    assert X.linkage(n, E, T, L) == X.linkage_slow(n, E, T, L)

if kind == 'sinks':
    models = sink_models(int(count))
elif count == 'all':
    models = X.all_models(int(kind))
else:
    models = random_models(int(kind), int(count))
for m in models:
    tally['models'] += 1
    test(m, kind == 'sinks')
print('check_theorems.py', *sys.argv[1:])
for k, v in tally.items():
    print('  ', k + ':', v)
if failures:
    for k, info in failures.items():
        print('FAIL:', k, 'n, E, In, Out =', info)
    sys.exit(1)
if altered:
    print('NOTHING FOUND: the altered statement did not fail on these models')
    sys.exit(3)
assert not any(k.startswith('FAIL') for k in tally)
# (reduction, Theorem 1, Theorem 3, Theorem 4 rank); exact for "all", lower bounds for random models
got = tuple(tally[k] for k in ('reduction', 'Theorem 1', 'Theorem 3', 'Theorem 4, generic rank'))
if (kind, count) in (('2', 'all'), ('3', 'all')):
    assert got == {'2': (24, 52, 42, 2), '3': (1440, 3040, 1938, 72)}[kind], got
elif kind != 'sinks' and int(count) >= 100:
    assert min(got[:3]) >= int(count), got
elif kind == 'sinks' and int(count) >= 100:
    assert got[3] >= 5 * int(count) and tally[HARD] >= int(count) // 4, tally
print('OK: no failure')
