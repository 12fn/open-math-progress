"""Compare the gluing tables found by two runs of a search.

    python3 -B sametables.py NEWLOG RECORDEDLOG

Works for the logs of enumerate.cpp and of frontier.py. The numbers of calls and
of inequalities depend on the compiler, the processor and the linear algebra
library, because rounding decides which face is glued next. They are not compared.
Compared are the starting counts and the tables, up to relabelling (reflections
allowed). Needs only python3.
"""
import sys
from itertools import permutations
ORDERS = list(permutations(range(4)))

def canonical(table):
    """Least code over all starting tetrahedra and vertex orders."""
    n = len(table)//4
    best = None
    for start in range(n):
        for order in ORDERS:
            name, old = {start: 0}, [(start, order)]
            code = []
            for t, x in old:                      # x[i] = old name of new vertex i
                for i in range(4):
                    u, p = table[4*t+x[i]]
                    y = tuple(p[v] for v in x)
                    if u not in name:
                        name[u] = len(old)
                        old.append((u, y))
                    z = old[name[u]][1]
                    code.append((name[u], tuple(z.index(v) for v in y)))
            assert len(old) == n, 'not connected'
            if best is None or code < best:
                best = code
    return tuple(best)

def table(words, sep):
    out = [(int(a), tuple(map(int, p))) for a, p in (w.split(sep) for w in words)]
    assert out and len(out)%4 == 0
    for i, (u, p) in enumerate(out):              # the pairing goes back and forth
        v, q = out[4*u+p[i%4]]
        assert v == i//4 and all(q[p[k]] == k for k in range(4)), 'bad gluing'
    return canonical(out)

def read(name):
    lines = open(name).read().splitlines()
    assert not any('GUARD' in x for x in lines), 'size guard hit in '+name
    if any(x.startswith('== ') for x in lines):   # enumerate.cpp, several runs
        runs = []
        for x in lines:
            if x.startswith('== '):
                runs.append(([x], []))
            elif x.startswith(('raw stars', 'markings', 'infeasible')):
                runs[-1][0].append(x)
            elif x.startswith('SURVIVOR'):
                w = x.split()
                runs[-1][0].append(' '.join(w[:4]))
                runs[-1][1].append(table(w[4:], ':'))
        for head, found in runs:
            assert found and len(set(found)) == len(found), 'no table, or one twice'
        return [(sorted(head), sorted(found)) for head, found in runs]
    assert lines[-1].startswith('COMPLETE'), 'unfinished run in '+name
    found = {table(x.split()[1:], '/') for x in lines if x.startswith('leaf ')}
    assert found
    return [(lines[0], sorted(found))]

if __name__ == '__main__':
    new, recorded = map(read, sys.argv[1:3])
    if new != recorded:
        sys.exit('the two runs differ in their starting counts or their tables')
    print('same starting counts and tables as in the recorded run; numbers of tables:',
          *[len(found) for _, found in new])
