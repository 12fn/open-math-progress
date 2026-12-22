"""The small cases on the page: every word for n = 2, and the counts for n = 1 to 4."""
from collections import Counter
from itertools import permutations


def legal(w):
    # Between the two copies of a number there are only larger numbers.
    for a in set(w):
        i = w.index(a)
        j = w.index(a, i+1)
        if any(b < a for b in w[i+1:j]):
            return False
    return True


def park(w):
    spots = []
    for a in w:
        s = a
        while s in spots:
            s += 1
        spots.append(s)
    return spots


for n in range(1, 5):
    counts = Counter()
    for w in sorted(set(permutations([a for a in range(1, n+1) for _ in (0, 1)]))):
        if legal(w):
            spots = park(w)
            lucky = sum(a == s for a, s in zip(w, spots))
            counts[lucky] += 1
            if n == 2:
                print('preferences', *w, '| spots', *spots, '| lucky cars', lucky)
    print('n =', n, '| words', sum(counts.values()),
          '| with 1, 2, ... lucky cars:', *(counts[k] for k in range(1, n+1)))
