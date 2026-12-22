"""The tables that a search left: which are they, and what is their geometry?

    python3 -B further.py tables LOG ...     needs only python3
    python3 -B further.py geometry LOG       needs python-flint, numpy, sympy, regina

LOG is the output of search.cpp or of one run of ../extension/enumerate.cpp.
"tables" stops if a size guard was hit. It names the tables that are in the
recorded logs of ../extension.md, up to relabelling, and prints the
sizes of the others. With several logs it also requires the same tables in all.
"geometry" treats the tables with 20 tetrahedra: signature, homology, cusps,
certified volume and deficit, and double covers.
"""
import re
import sys
from pathlib import Path
EXT = Path(__file__).resolve().parent.parent/'extension'
sys.path.insert(0, str(EXT))
from sametables import table

def rows(name):
    text = Path(name).read_text()
    hits = re.search(r'GUARD HITS (\d+)', text)       # search.cpp always prints this
    assert (int(hits[1]) == 0) if hits else ('nodes:' in text and 'GUARD' not in text), \
        'size guard hit, or unfinished run: '+name
    lines = [x for x in text.splitlines() if x.startswith(('n=', 'SURVIVOR '))]
    out = [[w for w in x.split() if ':' in w] for x in lines]
    assert out
    return out

def names():
    known = {}
    for x in (EXT/'logs/cpp').read_text().splitlines():
        if x.startswith('SURVIVOR'):
            w = x.split()
            known[table(w[4:], ':')] = {'n=10': 'M_*', 'n=16': 'one of A_1, A_2, A_3', 'n=17': 'N'}[w[1]]
    assert len(known) == 5
    return known

def tables(files):
    known, first = names(), None
    for name in files:
        found = [table(w, ':') for w in rows(name)]
        assert len(set(found)) == len(found)
        if first is None:
            first = set(found)
        assert set(found) == first, 'different tables in '+name
        print(Path(name).name+':', 'tables found:', len(found), '-',
              '; '.join(sorted(known.get(t, 'a further one with %d tetrahedra' % (len(t)//4)) for t in found)))

def geometry(name):
    import regina
    import stationary as st
    import tables as tb
    for w in rows(name):
        if len(w) != 80:
            continue
        T = tb.build([(int(a), list(map(int, p))) for a, p in (x.split(':') for x in w)])
        s = T.isoSig()
        print(s, T.size(), 'orientable' if T.isOrientable() else 'nonorientable', T.homology(),
              [str(v.linkType()) for v in T.vertices()])
        c, K = st.solve(*st.constraints(s))
        st.certify(c, K, K.T, [1]*K.rows, 893.5)
        print('double covers', tb.covers(s))

if __name__ == '__main__':
    if len(sys.argv) < 3 or sys.argv[1] not in ('tables', 'geometry'):
        sys.exit(__doc__)
    if sys.argv[1] == 'tables':
        tables(sys.argv[2:])
    else:
        geometry(sys.argv[2])
