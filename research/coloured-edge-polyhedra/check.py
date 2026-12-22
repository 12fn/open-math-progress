"""Check the certificates in red.json against the definition. No search is done here.

faces.json lists the faces of the 110 solids as vertex cycles. red.json lists the red
edges. Every other edge is blue. An edge has one colour, shared by its two faces.
"""
from collections import Counter
from pathlib import Path
import json

if not __debug__: raise SystemExit('Enable assertions')

def surface(fs):
    """Closed connected surface with Euler characteristic 2 and simple faces."""
    directed = Counter((a, b) for f in fs for a, b in zip(f, f[1:]+f[:1]))
    assert set(directed.values()) == {1} and all((b, a) in directed for a, b in directed)
    assert all(len(set(f)) == len(f) >= 3 for f in fs)
    points = {v for f in fs for v in f}
    assert len(points)-len(directed)//2+len(fs) == 2
    seen, todo = set(), [min(points)]
    near = {}
    for a, b in directed: near.setdefault(a, []).append(b)
    while todo:
        v = todo.pop()
        if v not in seen: seen.add(v); todo += near[v]
    assert seen == points

def verify(fs, witness, replace=False, blank=False):
    """replace: two reds on an 8-gon or 10-gon must have one blue edge between them.
    blank: an all-blue triangle is allowed. Returns the number of spaced pairs."""
    incidence, changes = Counter(), 0
    red = {tuple(e) for e in witness}
    assert len(witness) == len(red)
    for f in fs:
        cycle = [tuple(sorted((f[i-1], f[i]))) for i in range(len(f))]
        incidence.update(cycle)
        slots = [j for j, e in enumerate(cycle) if e in red]
        assert len(slots) in (1, 2) or (blank and len(f) == 3 and not slots)
        if len(slots) == 2:
            diff = slots[1]-slots[0]
            skip = replace and len(f) in (8, 10)
            assert min(diff, len(f)-diff) == (2 if skip else 1)
            changes += int(skip)
    assert red <= incidence.keys() and set(incidence.values()) == {2}
    return changes

here = Path(__file__).parent
solids = json.loads((here/'faces.json').read_text())
red = json.loads((here/'red.json').read_text())
assert red.keys() == solids.keys()
johnson = {k.split()[0] for k in solids if k[0] == 'J' and k.split()[0][1:].isdigit()}
assert len(solids) == 110 and johnson == {f'J{i}' for i in range(1, 93)}

# solid: (triangles of the truncated solid, most red slots the other faces can offer them)
bound = {'TruncatedCube': (8, 6), 'TruncatedDodecahedron': (20, 12),
         'J68': (20, 11+4), 'J69': (20, 10+8), 'J70': (20, 10+8)}
counts = Counter()
for name, fs in solids.items():
    surface(fs)
    key = name.split()[0]
    if key not in bound:
        verify(fs, red[name]['original'])
        counts['original rule'] += 1
    changed = any(len(f) in (8, 10) for f in fs)
    n = verify(fs, red[name]['replace' if changed else 'original'], replace=True)
    counts['replacement rule'] += 1
    if key in bound:
        need, offer = bound[key]
        assert n == need-offer
        verify(fs, red[name]['blank'], blank=True)
        sizes = Counter(map(len, fs))
        print(f'{key}: faces {dict(sorted(sizes.items()))}, need {need}, offered at most {offer}, '
              f'certificate with {n} spaced pairs')
print(sum(map(len, solids.values())), 'faces in', len(solids), 'solids')
print('certified', dict(counts))
assert counts == {'original rule': 105, 'replacement rule': 110}

# The hand rule for prisms and antiprisms, built explicitly.
def families(m):
    top, bot = list(range(m)), list(range(m, 2*m))
    for anti in (False, True):
        belt = []
        for i in range(m):
            j = (i+1) % m
            if anti: belt += [[top[i], top[j], bot[i]], [bot[i], bot[j], top[j]]]
            else: belt.append([top[i], top[j], bot[j], bot[i]])
        def meet(f, g):
            a, b = sorted(set(f) & set(g))
            return a, b
        cut = 2 if anti or m % 2 == 0 else 3
        w = [meet(top, f) for f in belt[:cut-1]]+[meet(bot, belt[cut-1])]
        w += [meet(belt[i], belt[i+1]) for i in range(cut, len(belt), 2)]
        yield [top, bot]+belt, w
for m in range(3, 61):
    for fs, w in families(m):
        for mode in (False, True): verify(fs, w, replace=mode)
print('prisms and antiprisms: rule checked for 3 to 60 sides')
