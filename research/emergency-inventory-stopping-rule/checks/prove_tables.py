"""All 280 parameter sets of the paper's Tables 5 to 8 (lambda=5, h=1, c_o=c_e=5), proved one by one.
For each: the first stop of the joint search, and whether the cost there is the least cost over all policies.
Takes several minutes. The output is in tables.log and is not part of verify.sh.

usage: prove_tables.py [PART PARTS]    to share the work between processes, e.g. "0 2" and "1 2"
"""
import sys
from fractions import Fraction as Q
from model import params, best, relaxed_lower

part, parts = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (0, 1)
SETS = [(b, Ko, r, nu, m) for b in (10, 100) for Ko in (10, 100) for r in (3, 5)
        for nu in ('0.1', '1', '2', '4', '10') for m in ('1', '.8', '.5', '.25', '.1', '.05', '.01')]
false = 0
for j, (b, Ko, r, nu, m) in enumerate(SETS):
    if j % parts != part:
        continue
    p = params(5, Q(nu) * Q(m), nu, 1, b, Ko, r * Ko, 5, 5)
    X, stop, B, S, done = {}, None, None, 0, False
    while not done:
        S += 1
        X[S] = best(p, S, 40)
        if B is None or X[S][1] < X[B][1]:
            B = S                                 # best level so far, by exact costs
        if stop is None and S > 1:
            if X[S][0] >= X[S - 1][1]:
                stop = S - 1
            else:
                assert X[S][1] < X[S - 1][0], 'undecided'
        # beyond S nothing beats level B?
        if stop is not None:
            done = any(relaxed_lower(p, S + 1, S + 1 + k) >= X[B][1] for k in (20, 50, 90, 150, 250))
        assert S < 130
    assert all(X[k][0] >= X[B][1] for k in X if k != B), 'undecided minimum'
    ok = B == stop
    false += not ok
    print('b=%d K_o=%d K_e/K_o=%d nu=%s mu/nu=%s: first stop %d %s' % (b, Ko, r, nu, m, stop,
          'is the minimum' if ok else 'FALSE, %.2f%% above the minimum at %d' % (100 * (X[stop][1] / X[B][1] - 1), B)),
          flush=True)
print('part %d of %d done, false stops: %d' % (part, parts, false))
