"""Palm-tree labelings of Robertson and Small with the path closed to a cycle.

Star centres 1..n. The block jn+1..(j+1)n goes on the cycle in its natural order, the
other blocks up to (m+1)n+1..(m+2)n are the leaves. Each block is matched to the centres.
The closing edge needs gcd(n-1, j+1) = 1."""
from math import gcd

def match(centres, block):
    owner = {}
    def augment(c, seen):
        for x in block:
            if x not in seen and gcd(c, x) == 1:
                seen.add(x)
                if x not in owner or augment(owner[x], seen):
                    owner[x] = c
                    return True
        return False
    assert all(augment(c, set()) for c in centres)
    return {c: x for x, c in owner.items()}

good, missed = 0, []
for n in range(3, 41):
    centres = range(1, n+1)
    for m in range(13):
        for j in range(1, m+2):
            assert gcd(j*n+1, (j+1)*n) == gcd(n-1, j+1)
        j = next((j for j in range(1, m+2) if gcd(n-1, j+1) == 1), None)
        if j is None:
            missed.append((n, m))
            continue
        blocks = {i: range(i*n+1, (i+1)*n+1) for i in range(1, m+2)}
        maps = {i: match(centres, blocks[i]) for i in blocks}
        labels = list(centres) + [x for f in maps.values() for x in f.values()]
        assert sorted(labels) == list(range(1, n*(m+2)+1))
        cycle = list(blocks[j])
        edges = list(zip(cycle, cycle[1:]+cycle[:1])) + [(c, f[c]) for f in maps.values() for c in centres]
        assert len(edges) == n*(m+2) and all(gcd(x, y) == 1 for x, y in edges)
        good += 1
print('complete labelings checked:', good, ' not covered:', len(missed), ' largest m among these:', max(m for n, m in missed))
# With m >= 9 no pair is left out unless n-1 is divisible by 2, 3, 5, 7 and 11.
left = [(n, m) for n in range(3, 30001) for m in range(9, 40) if all(gcd(n-1, i) > 1 for i in range(2, m+3))]
assert all(n % 2310 == 1 for n, m in left)
print('first pairs with m >= 9 not covered:', *left[:4])
