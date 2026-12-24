"""Three copies of each letter: 11 letters need not contain twins of size two, 12 letters always do (Section 1 of the paper)."""
from itertools import combinations, combinations_with_replacement
from math import comb

def shape(word, letters):
    name = {}
    return tuple(name.setdefault(x, len(name)) for x in word if x in letters)

word = 'ABCCDDEFGHIFGHIEJADEFIHGCABBJJKKK'
pairs = list(combinations(sorted(set(word)), 2))
assert len(set(word)) == 11 and all(word.count(x) == 3 for x in word)
assert not any(shape(word, p) == shape(word, q) for p, q in combinations(pairs, 2) if not set(p) & set(q))
print(word, 'has 11 letters and no twins of size two')

# Twelve letters without twins of size two: t+2 letters are not chosen as centres, and t triangles cover their pairs.
print('numbers t of triangles with enough pairs:', [t for t in range(11) if comb(t+2, 2) <= 3*t])
# t = 2 is impossible, because two triangles on four letters share a pair. In the case t = 1 three letters x, y, z meet
# in one way T, and for each other way k there is a letter that meets x, y, z in way k. Two such letters meet in one of
# their two ways. We insert these letters one after another, always for the way with the fewest possibilities.
ways = sorted({shape(''.join('A' if i in s else 'B' for i in range(6)), 'AB') for s in combinations(range(6), 3)})
assert len(ways) == 10
name = dict(zip(ways, 'abcdefghij'))

def insertions(w, c):
    for i, j, k in combinations_with_replacement(range(len(w)+1), 3):
        yield w[:i] + c + w[i:j] + c + w[j:k] + c + w[k:]

def fits(w, k, done):
    return (all(shape(w, name[k]+x) == k for x in 'xyz')
            and all(shape(w, name[k]+name[j]) in (j, k) for j in done))

def search(w, left, done):
    """Number of partial words visited. Stops with an error if all letters can be inserted."""
    assert left, 'a word with 12 letters and no twins of size two: ' + w
    options = {k: {v for v in insertions(w, name[k]) if fits(v, k, done)} for k in left}
    k = min(left, key=lambda k: (len(options[k]), k))
    return 1 + sum(search(v, [j for j in left if j != k], done+[k]) for v in sorted(options[k]))

for T in ways:
    start = {shape(v, 'xyz'): v for u in insertions('xxx', 'y') for v in insertions(u, 'z')
             if shape(u, 'xy') == shape(v, 'xz') == shape(v, 'yz') == T}
    for w in start.values():
        print(''.join('AB'[i] for i in T), 'three times:', ''.join('xyz'[i] for i in shape(w, 'xyz')),
              ' partial words:', search(w, [k for k in ways if k != T], []))
print('12 letters: impossible to avoid twins of size two')
