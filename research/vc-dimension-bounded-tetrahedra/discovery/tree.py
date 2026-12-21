"""Choose one complete depth-four tree and relabel for presentation."""
from functools import lru_cache
import sys

pts = [next(sys.stdin).strip() for _ in range(16)]
templates = {}
for line in sys.stdin:
    outside, inside, *faces = map(int, line.split())
    templates[(outside, inside)] = faces


@lru_cache(None)
def trees(outside, inside):
    """Keep a tree for each possible set (size at most 8) of queried bits."""
    used = outside | inside
    if used.bit_count() == 4:
        if (outside, inside) in templates:
            return {used: [(outside, inside)]}
        return {}
    best = {}
    for i in range(16):
        bit = 1 << i
        if used & bit:
            continue
        left = trees(outside | bit, inside)
        if not left:
            continue
        right = trees(outside, inside | bit)
        for x in left:
            for y in right:
                if (x | y).bit_count() <= 8:
                    best[x | y] = left[x] + right[y]
    return best


choices = trees(0, 0)


def weight(mask):
    faces = {f for key in choices[mask] for f in templates[key]}
    return mask.bit_count(), len(faces)


picked = min(choices, key=weight)
order = [8, 7, 6, 2, 3, 1, 11, 14, 0, 4, 5, 9, 10, 12, 13, 15]
for i in order:
    print(pts[i])
for p, q in choices[picked]:
    word = ''.join('-' if p >> i & 1 else '+' if q >> i & 1 else '.' for i in order)
    triples = [''.join(f'{j:X}' for j,i in enumerate(order) if (t >> i) & 1)
               for t in templates[p, q]]
    print(word, *sorted(triples))
