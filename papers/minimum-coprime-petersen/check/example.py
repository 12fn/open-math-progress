"""The small examples of the README and of the paper. The minima here come from trying all labelings."""
from math import gcd
from graphs import petersen, coprime

def exists(edges, size, top):
    """Is there a coprime labeling with labels at most top? Plain backtracking, no theory."""
    nb = [[] for _ in range(size)]
    for a, b in edges: nb[a].append(b); nb[b].append(a)
    order = []
    while len(order) < size:
        order.append(max((x for x in range(size) if x not in order), key=lambda x: sum(y in order for y in nb[x])))
    lab = [0]*size
    def go(k):
        if k == size: return True
        x = order[k]
        for l in range(1, top+1):
            if l not in lab and all(gcd(l, lab[y]) == 1 for y in nb[x] if lab[y]):
                lab[x] = l
                if go(k+1): return True
                lab[x] = 0
        return False
    return list(lab) if go(0) else None

for n, s in ((3, 1), (4, 1), (5, 1), (5, 2), (6, 1)):
    top = 2*n
    while not (l := exists(petersen(n, s), 2*n, top)): top += 1
    assert coprime(l, petersen(n, s), top)
    print(f'GP({n},{s}): {2*n} points, smallest possible largest number {top}, for example', l[:n], l[n:])

print('The drawn examples, with the numbers in the order v_0, v_1, ... and u_0, u_1, ...')
for n, s, v, u in ((3, 1, (2, 1, 3), (5, 4, 7)),
                   (6, 2, (2, 9, 1, 8, 3, 11), (5, 13, 4, 15, 7, 14)),
                   (9, 3, (2, 9, 16, 1, 10, 17, 3, 8, 15), (5, 14, 21, 4, 11, 20, 7, 13, 19))):
    k, m = n//3, 7*(n//3)+(n//3+1) % 2
    assert n == 3*k and s == k and coprime(v+u, petersen(n, s), m)
    print(f'GP({n},{s}): largest number {m}, all {3*n} links coprime')
