"""Exact check of the one-entry examples in certificates/entry.json.

For every market it finds all competitive prices with condition (1) of proof.md,
requires that there is only one, and checks the listed division of the chores
against the definition of a competitive division. Then it checks that the
incumbent B is worse off after A joins. Fractions only, no rounding.
"""
from fractions import Fraction as F
from pathlib import Path
import json, sys

# The cost rows are fixed here, so that a changed certificate cannot change the claim.
A, B, C = (7, 13), (7, 13), (12, 13)
A2, B2, C2, D2 = (30, 70), (35, 65), (48, 52), (60, 40)
ROWS = {'main': {'before': [B, C, C], 'after': [A, B, C, C]},
        'distinct': {'before': [B2, C2, D2], 'after': [A2, B2, C2, D2]}}

def require(test, message):
    if not test:
        raise ValueError(message)

def clearing_prices(rows):
    """All t with #{n U_i < t} <= t <= #{n U_i <= t}, where U_i = a_i/(a_i+b_i).

    Between two neighbouring thresholds n U_i both counts are equal, so t must
    be a whole number there. Hence thresholds and 1..n-1 are the only candidates.
    """
    n = len(rows)
    th = [n * a / (a + b) for a, b in rows]
    candidates = set(th) | {F(k) for k in range(1, n)}
    return sorted(t for t in candidates
                  if sum(x < t for x in th) <= t <= sum(x <= t for x in th))

def check_market(rows, m):
    n = len(rows)
    p, q = map(F, m['prices'])
    require(p > 0 and q > 0 and p + q == n, 'prices')
    require(clearing_prices(rows) == [p], 'unique price')
    earned = list(map(F, m['earned_on_chore_one']))
    require(len(earned) == n and all(0 <= w <= 1 for w in earned), 'earnings')
    bundles = [(w / p, (1 - w) / q) for w in earned]
    require(all(sum(z[k] for z in bundles) == 1 for k in (0, 1)), 'supply')
    cost = [a * x + b * y for (a, b), (x, y) in zip(rows, bundles)]
    # min(a/p, b/q) is the least cost of earning 1 at these prices.
    require(all(c == min(a / p, b / q) for c, (a, b) in zip(cost, rows)), 'cheapest bundle')
    require(cost == list(map(F, m['disutility'])), 'disutility')
    return dict(zip(m['names'], cost))

def verify(c):
    require(set(c) == set(ROWS), 'examples')
    for name, markets in ROWS.items():
        cost = {}
        for when, fixed in markets.items():
            rows = [(F(a), F(b)) for a, b in fixed]
            m = c[name][when]
            require([tuple(map(F, r)) for r in m['rows']] == rows, 'rows')
            require(m['names'] == {'before': 'BCD', 'after': 'ABCD'}[when], 'names')
            cost[when] = check_market(rows, m)
        before, after = cost['before']['B'], cost['after']['B']
        require(after > before, 'B worse off')
        print(f'PASS {name}: one competitive price before and after, B goes from {before} to {after}')

if __name__ == '__main__':
    verify(json.loads(Path(sys.argv[1] if len(sys.argv) > 1 else
                           'certificates/entry.json').read_text()))
