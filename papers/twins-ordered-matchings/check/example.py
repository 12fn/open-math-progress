"""The small examples in the README and in Section 1 of the paper. Twins are searched for in the word alone."""
from itertools import combinations

def shape(word, letters):
    """The word that remains when only these letters are kept, with the letters renamed in order of appearance."""
    name = {}
    return tuple(name.setdefault(x, len(name)) for x in word if x in letters)

def twins(word, size):
    """Two disjoint sets of `size` letters whose remaining words agree up to renaming, or None."""
    seen = {}
    for a in combinations(sorted(set(word)), size):
        for b in seen.setdefault(shape(word, a), []):
            if not set(a) & set(b):
                return b, a
        seen[shape(word, a)].append(a)

def largest(word):
    best = 0
    while 2*(best+1) <= len(set(word)) and twins(word, best+1):
        best += 1
    return best

def keep(word, letters):
    return ''.join(x for x in word if x in letters)

for word in ('ABABCADBCCDD', 'AABECBDEEBDACCD', 'ABCCDDEFGHIFGHIEJADEFIHGCABBJJKKK'):
    n = len(set(word))
    assert all(word.count(x) == 3 for x in word)
    size = largest(word)
    a, b = twins(word, size)
    print(f'{word}: {n} letters, largest twins have size {size}, for example {"".join(a)} and {"".join(b)}:',
          keep(word, a), keep(word, b))
