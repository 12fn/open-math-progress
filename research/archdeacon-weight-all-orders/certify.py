"""Exact five-vertex certificate for proof.md. Standard Python 3, no input."""
from itertools import combinations, permutations, product
from collections import Counter

V = tuple(range(5))
quads = [tuple(x for x in V if x != r) for r in V]
mix = (106, 2, 6, 1)

def orientation(row, b, c, d):
    # A rotation starts at b for this comparison.
    j = row.index(b)
    return 1 if (row.index(c)-j) % 4 < (row.index(d)-j) % 4 else -1

def signs(rows, Q):
    return [(-1)**k * orientation(rows[v], *(w for w in Q if w != v))
            for k, v in enumerate(Q)]

def profile(rows):
    # Store each adjusted vector with its vertices in increasing order.
    S = [signs(rows, Q) for Q in quads]
    odd = [i for i in V if abs(sum(S[i])) == 2]
    assert len(odd) in (0, 2, 4)
    C = sum(sum(A) == 0 for A in S)
    minority = {i: quads[i][S[i].index(-sum(S[i])//2)] for i in odd}
    D = [0]*8
    for x, y in combinations(odd, 2):
        # The extension x occurs on V minus y.
        T = [z for z in V if z != x and z != y]
        i, j = minority[y], minority[x]
        l = orientation(rows[x], *T) * orientation(rows[y], *T)
        q = (i == x) + (j == y)
        D[q] += 1
        D[4+q] += l
        if q == 0:
            D[3] += 3 * int(i == j) - 1
            D[7] += l * (3 * int(i == j) - 1)
    W = [0]*4  # twice the expected number of odd crossing pairs, summed over roots
    for r, Q in enumerate(quads):
        for b in Q[1:]:
            a = Q[0]
            c, d = (v for v in Q if v not in (a,b))
            A, B, C1, D1 = signs(rows, (a,b,c,d))
            L = A+B-C1-D1
            for mode in range(4):
                fixed, first, second = L, 0, 0
                for u,v,w,h,f in [(a,b,c,d,1),(a,b,d,c,-1),
                                  (c,d,a,b,-1),(c,d,b,a,1)]:
                    if h not in odd:
                        continue
                    j = minority[h]
                    use = (mode == 1 or (mode == 2 and j in (r,w))
                           or (mode == 3 and j == w))
                    if use:
                        m = sum(signs(rows, (u,v,w,r)))//2
                        fixed += 2*f*(m if j in (u,v) else -m)
                    elif u == a:
                        first += 2*f
                    else:
                        second += 2*f
                twice = 0
                for i,j in product((-1,1),repeat=2):
                    z = fixed + first*i + second*j
                    assert z % 4 == 0
                    twice += (z//4) % 2
                assert twice % 2 == 0
                W[mode] += twice//2
    return len(odd), tuple(w-2*C for w in W), tuple(D)

def local(rows):
    u, V, D = profile(rows)
    inner = sum(x*y for x,y in zip(D,(289,-306,324,665,2835,3780,5040,0)))
    gap = 22107*u - inner - 35*sum(p*w for p,w in zip(mix,V))
    assert gap >= 0, (rows, V, inner, gap)
    return u, gap

def main():
    choices = []
    for Q in quads:
        choices.append([(Q[0],)+p for p in permutations(Q[1:])])
    H = Counter(local(rows) for rows in product(*choices))
    assert sum(H.values()) == 7776
    for u in (0,2,4):
        hist = {g:h for (k,g),h in sorted(H.items()) if k == u}
        print(f'U={u} count={sum(hist.values())} min={min(hist)} tight={hist.get(0,0)}')
        print(hist)
    diagonal = 3*17**2 + 18**2 + 315*(3*3**2+4**2) + 665*3*2
    inside = sum(p*x for p,x in zip(mix,(12,0,6,9)))
    assert 2*4*22107 - diagonal - 2*35*inside == 2*32970
    assert sum(mix) == 115 and 2*35*115 == 8050 and 4*22107 < 11*8050
    print('certificate OK')

if __name__ == '__main__':
    main()
