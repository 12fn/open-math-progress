"""The example of the README with ten points, straight from the definition."""
from itertools import combinations

chords = [(0, 4), (1, 2), (3, 8), (5, 6), (7, 9)]
pair = lambda a, b: (min(a, b), max(a, b))
length = lambda e: min(e[1]-e[0], 10-e[1]+e[0])

# With ten points a copy uses all of them, so it is one of ten rotations.
copies = [{pair((a+r) % 10, (b+r) % 10) for a, b in chords} for r in range(10)]
pairs = set(combinations(range(10), 2))
host = {e for e in pairs if length(e) != 2}
print('lengths of the five chords', *[length(e) for e in chords])
print('chords in the host', len(host))
assert not any(c <= host for c in copies)
for e in sorted(pairs-host):
    r = [i for i, c in enumerate(copies) if c-host == {e}]
    assert len(r) == 1
    print('adding', e, 'completes the pattern turned by', r[0])
