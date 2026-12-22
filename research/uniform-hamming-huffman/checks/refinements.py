"""Checks for refinements.md. Python 3 standard library, integers only, no solver. Written by the page builder.
Part 1  the recursion LB(N), any number of lengths, and explicit codes with at most two lengths, N <= 70
Part 2  the finite facts used by hand for the cells that the recursion leaves open
Part 3  Theorem A: the counting bound with exact neighbourhood sizes, h = 6..12
Part 4  Theorem A: the tight case by full enumeration, h = 6..9"""
from functools import lru_cache
from itertools import combinations, product

pop = lambda v: bin(v).count('1')
INF = 10**9

# ---------- least neighbourhoods ----------
def harper(m):
    """closed[a] = |closed neighbourhood| of the first a vertices of Q_m in Harper's order (weight, then lexicographic)."""
    order = sorted(range(2**m), key=lambda v: (pop(v), [-(v >> i & 1) for i in reversed(range(m))]))
    seen, out = set(), [0]
    for v in order:
        seen |= {v, *(v ^ (1 << i) for i in range(m))}
        out.append(len(seen))
    return order, out

ORDER, CLOSED = {}, {}
for m in range(0, 12):
    ORDER[m], CLOSED[m] = harper(m)

def least(a, n):                      # least |N(L)| for a words of length n pairwise at distance >= 2
    return CLOSED[n-1][a]
def free(a, n):                       # most prefixes of length n that can still be extended
    return 2**n - a - least(a, n)

for m in range(0, 5):                 # Harper's theorem checked over all subsets of Q_0..Q_4
    ball = [1 << v | sum(1 << (v ^ (1 << i)) for i in range(m)) for v in range(2**m)]
    cover = [0] * 2**2**m
    best = [INF] * (2**m + 1)
    for A in range(2**2**m):
        if A:
            low = A & -A
            cover[A] = cover[A ^ low] | ball[low.bit_length()-1]
        best[pop(A)] = min(best[pop(A)], pop(cover[A]))
    assert best == CLOSED[m]

# ---------- Part 1 ----------
@lru_cache(None)
def spread(P, j):
    """least sum of LB(j_p) over P prefixes with sum j_p = j"""
    if j == 0: return 0
    if P <= 0: return INF
    if P == 1: return LB(j)
    if P >= j: return j
    return min(spread(P//2, i) + spread(P - P//2, j-i) for i in range(j+1))

def cells(N):
    """{(s,a): lower bound for codes with first level s and a symbols there}, for all s that can matter"""
    out, s = {}, 1
    while True:
        for a in range(1, min(N, 2**(s-1)) + 1):
            f = free(a, s)
            out[s, a] = s*N if a == N else s*N + spread(f, N-a) if f > 0 else INF
        if 2**(s-1) >= N: return out  # one level is enough here, and larger s cost more
        s += 1

@lru_cache(None)
def LB(N):
    return 1 if N == 1 else min(cells(N).values())

def D(x, y): return sum(a != b for a, b in zip(x, y))
def good(C): return all(D(x, y) >= 2 for x, y in combinations(C, 2))

def two_lengths(N):
    """an explicit code with at most two lengths, from the first a rows in Harper's order"""
    top = 1 if N == 1 else (N-1).bit_length() + 1
    best = (top*N, top, N, 0)
    for s in range(2, top):
        for a in range(1, min(N-1, 2**(s-1)) + 1):
            if free(a, s) > 0:
                d = 1
                while free(a, s) * 2**(d-1) < N - a: d += 1
                best = min(best, (s*N + d*(N-a), s, a, d))
    total, s, a, d = best
    L = [v << 1 | pop(v) & 1 for v in ORDER[s-1][:a]]
    code = [format(v, f'0{s}b') for v in L]
    if d:
        bad = set(L) | {v ^ (1 << i) for v in L for i in range(s)}
        P = [v for v in range(2**s) if v not in bad]
        assert len(P) == free(a, s)
        # fixed parity of the whole word: any two words under these prefixes differ in at least two places
        more = [format(p, f'0{s}b') + format(w << 1 | (pop(p) + pop(w)) & 1, f'0{d}b') for w in range(2**(d-1)) for p in P]
        code += more[:N-a]
    assert len(code) == N and good(code) and sum(map(len, code)) == total and len(set(map(len, code))) <= 2
    return total

def part1():
    left = {}
    for N in range(1, 71):
        t = two_lengths(N)
        if N == 1: continue
        for c, v in cells(N).items():
            if v < t: left.setdefault(c, {})[N] = t - v
    print('Part 1. Cells (first level, symbols there) where the recursion is below the best code with two lengths,')
    print('        with {N: missing amount}, for 2 <= N <= 70:')
    for c, v in sorted(left.items()): print('       ', c, v)
    assert set(left) == {(5, 1), (6, 1), (6, 16), (6, 26), (7, 57)}
    assert set(left[5, 1]) == set(range(37, 53)) and left[6, 1] == {70: 1} and left[7, 57] == {70: 1}
    assert left[6, 16] == {39: 1} and left[6, 26] == {37: 1, 39: 1}
    return left

# ---------- Part 2 ----------
def words(depth): return [''.join(w) for l in range(1, depth+1) for w in product('01', repeat=l)]

def part2(left):
    # (5,1): slack needed at each N, by hand argument
    for N, miss in left[5, 1].items():
        t = two_lengths(N)
        assert t - (8*N - 55) == miss <= 4
        assert N - 1 > 26 + 6 + 1                      # nearly all prefixes single: too few symbols
        assert 53 - N >= miss                          # nearly all double, no isolated vertex
        assert max(3, 52 - N) >= miss                  # nearly all double, one isolated vertex
    V = [v for v in range(32) if pop(v) >= 2]
    assert len(V) == 26
    for k in range(4):
        for Z in combinations(V, k):
            rest = set(V) - set(Z); sizes = []
            while rest:
                stack = [rest.pop()]; n = 1
                while stack:
                    v = stack.pop()
                    for i in range(5):
                        u = v ^ (1 << i)
                        if u in rest: rest.remove(u); stack.append(u); n += 1
                sizes.append(n)
            sizes.sort()
            assert len(sizes) == 1 or (k == 3 and len(sizes) == 2 and sizes[0] == 1)
    # (6,16): P has at most 22 vertices, and 17 words have a larger neighbourhood than 26
    assert free(16, 6) == 22 and least(16, 6) == 26 and least(17, 6) > 26
    # (6,26)
    assert free(26, 6) == 7
    print('Part 2. Facts for the cells (5,1), (6,16), (6,26): confirmed. (6,1) and (7,57) are Theorem A.')

# ---------- Part 3 ----------
def kraft(P, j):                      # inequality (K) for all d at once
    return max((d+2)*j - 2**d * P for d in range(0, 14)) if P > 0 else INF

def part3():
    for h in range(6, 13):
        M = 2**(h-1); short = set()
        for q in range(1, h+1):
            if h == 6 and q == 6: continue
            N = M + q; target = h*N + (4*q if q < h else 4*h - 1)
            for s in range(1, h+1):
                for a in range(1, 2**(s-1) + 1):
                    v = s*N + max(N - a, kraft(free(a, s), N-a)) if free(a, s) > 0 else INF
                    if v < target: short.add((s - h, a if s < h else a - M, q - h, target - v))
        print(f'Part 3. h={h}: counting falls short only at (s-h, a or a-M, q-h, by):', sorted(short))
        assert short == ({(-1, 1, -1, 1), (0, -h, -1, 1)} | ({(-1, 1, 0, 2), (0, -h, 0, 1)} if h > 6 else set()))

# ---------- Part 4 ----------
def star(n, J, depth=4, most=4):
    """least total length of J words below a vertex c of Q_n and its n neighbours, words of length <= depth,
    at most `most` words below each prefix. Words below c and below a neighbour conflict iff one is a prefix of the other."""
    W = words(depth); ln = [len(w) for w in W]
    same = [sum(1 << j for j, y in enumerate(W) if D(x, y) < 2) for x in W]
    edge = [sum(1 << j for j, y in enumerate(W) if D(x, y) < 1) for x in W]
    full = (1 << len(W)) - 1
    @lru_cache(None)
    def leaf(av):                     # least total of 0..most compatible words inside the set av
        B = [0] + [INF]*most
        def go(av, j, c):
            B[j] = min(B[j], c)
            while av and j < most:
                i = (av & -av).bit_length() - 1; av &= av - 1
                go(av & ~same[i], j+1, c + ln[i])
        go(av, 0, 0); return B
    @lru_cache(None)
    def leaves(av):
        A = [0] + [INF]*J
        for _ in range(n):
            A = [min(A[j-i] + leaf(av)[i] for i in range(min(j, most)+1)) for j in range(J+1)]
        return A
    ans = INF
    def centre(av, forbidden, j, c):
        nonlocal ans
        ans = min(ans, c + leaves(full & ~forbidden)[J-j])
        while av and j < min(most, J):
            i = (av & -av).bit_length() - 1; av &= av - 1
            centre(av & ~same[i], forbidden | edge[i], j+1, c + ln[i])
    centre(full, 0, 0, 0)
    return ans

def part4():
    for h in range(6, 10):
        for q in ([h-1, h] if h > 6 else [h-1]):
            target = 4*q if q < h else 4*h - 1
            # five words below one prefix, or a word of length five, already reach the target
            J = q + h
            assert LB(5) + 3*(J-5) - 2*h >= target and 5 + 3*(J-1) - 2*(h+1) >= target
            v = star(h, J); assert v == target
            print(f'Part 4. h={h}, {2**(h-1)+q} symbols, tight case: least excess {v}, total {h*(2**(h-1)+q)+v}')

if __name__ == '__main__':
    part2(part1()); part3(); part4()
    print('refinements.py: all checks passed')
