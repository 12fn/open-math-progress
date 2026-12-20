"""Validate the SAT model of sat3.py: a known 3-colour witness (from the folder's generator,
re-oriented to the model's normal form) must be accepted with all labels fixed, and a
corrupted one (two labels swapped so that it is no longer 3-coloured) must be rejected."""
import sys, os, json
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..'))
import sat3
from mycheck import build, verify
sys.path.insert(0, os.path.join(here, '..'))
cwd = os.getcwd(); os.chdir(os.path.join(here, '..')); import label; os.chdir(cwd)

def normal_form(a, b, m, rows):
    edges = build(a, b, m, rows)
    w = {}
    for x, y, l in edges:
        w[x] = w.get(x, 0) + l; w[y] = w.get(y, 0) + l
    t = [w[("x", c, 0)] for c in range(a)]
    # order colours by type counts (model's pattern convention)
    from collections import Counter
    cnt = Counter(t)
    cols = sorted(set(w.values()), key=lambda v: (-cnt.get(v, 0), v))
    idx = {v: i for i, v in enumerate(cols)}
    pat = tuple(cnt.get(v, 0) for v in cols)
    order = sorted(range(a), key=lambda c: idx[t[c]])
    new = []
    for c in order:
        ti = idx[t[c]]; rest = [k for k in range(3) if k != ti]
        for i in range(b):
            r = rows[c*b+i]
            if idx[w[("u", c, i)]] != rest[0]:  # swap u,v
                r = [r[0]] + [r[1+2*j+o] for j in range(m) for o in (1, 0)]
            new.append(r)
    return pat, new

for (a, b, m) in [(2, 3, 4), (2, 3, 5), (4, 3, 5)]:
    _, rows = label.witness(a, b, m)
    assert len(verify(a, b, m, rows)) == 3
    pat, nf = normal_form(a, b, m, rows)
    assert len(verify(a, b, m, nf)) == 3
    fixed = {}
    for r_i, r in enumerate(nf):
        for k, l in enumerate(r):
            fixed[r_i*(2*m+1)+k] = l
    st = sat3.solve_pattern(a, b, m, pat, 0, symbreak=False, fixed=fixed)[0]
    bad = dict(fixed); e1, e2 = 0, 1
    bad[e1], bad[e2] = fixed[e2], fixed[e1]
    st2 = sat3.solve_pattern(a, b, m, pat, 0, symbreak=False, fixed=bad)[0]
    print((a, b, m), 'pattern', pat, 'witness accepted:', st, '| corrupted:', st2)
