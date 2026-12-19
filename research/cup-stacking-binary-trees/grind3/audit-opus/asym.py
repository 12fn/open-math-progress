#!/usr/bin/env python3
"""Independent exact-integer re-derivation of the Section 3 construction (proof.md).

For a given weight w >= W and tail l (or the band), this recomputes every
quantity of Sections 3.1-3.4 with integers only (no floating point, no
use of the proof's rounded constants) and asserts every property the proof
needs at that instance:
  * k, n_0, n_1 positive; counts of block types nonnegative and summing to q;
  * q a multiple of Q/15, 15q < T, b >= Q-1 (all residues reachable);
  * an x in [0,b] making D_1 = 0 mod Q exists; then D_0 = 0 mod Q,
    D_0 + D_1 = T - 15q, D_0, D_1 > 0;
  * mass balance per side;
  * path packets (l >= L): legal collection indices, sizes, <= w/2 + 1;
  * Section 2 hypotheses: every remaining demand > 2P^2, and >= n_j * P
    packets of each of two consecutive sizes (using the actual [F1] donor
    vectors at L = 45, 100, and the 1/10-fraction lower bound at L >= 32770);
  * upper packet sizes <= P;
  * the recursive resources: P-1 >= W, P < w, max(L(P), L(P-1)) <= L/2 and
    <= L-1, v = 2L-4 in [W, w), L-5 >= L(v), Q <= 32*sqrt(J).
No code from grind3 is imported.
"""
import sys, random

W = 1 << 16
# [F1] donor stack counts per height (0..3), extracted from wide/ and bank/
# (weights 89, 90 at level 12; 199 at level 13, 200 at level 14).
DONOR = {
    45: {89: (8, 29, 30, 21), 90: (7, 30, 30, 20), 'level': 12},
    100: {199: tuple(2 * x for x in (4, 15, 30, 29)), 200: (18, 39, 53, 45), 'level': 14},
}


def clog2(w):
    return (w - 1).bit_length()  # ceil(log2 w) for w >= 1


def Lof(w):
    assert w >= W
    if w < 1 << 20:
        return 45
    if w < 1 << 46:
        return 100
    return max(W // 2 + 2, 4 * clog2(w))


def nearest(num, den):
    # nearest integer to num/den (den > 0), no ties possible here
    q, r = divmod(2 * num + den, 2 * den)
    return q


def check(w, l=None):
    """l=None: band theorem at w. Otherwise export Z+(L,l,w-L)."""
    L = Lof(w)
    P = 2 * L
    J = 1 << L
    T = 15 * J // 16
    assert 4 * L <= w
    band = l is None
    H = T if band else J
    c = w - L
    if not band:
        assert 0 <= l < c
    # --- resources (3.1)
    if L in DONOR:
        s = DONOR[L]['level']
    else:
        assert P - 1 >= W and P < w
        s = max(Lof(P), Lof(P - 1))
        assert 2 * s <= L and s <= L - 1
        v = 2 * L - 4
        assert W <= v < w and L - 5 >= Lof(v)
    Q = 15 << (s - 3)
    assert Q * Q <= 1024 * J  # Q <= 32 sqrt(J)
    # --- upper supplies (3.2)
    paths = []
    if band:
        U = [0, 0]
        delta = [0, 0]
    else:
        up = J // 16 - 1  # cups in each upper tree of height L-5
        assert up == (1 << (L - 4)) - 1
        U = [up, up + 1 + l]
        delta = [-1, l]
        assert U[0] + T == H + delta[0] and U[1] + T == H + delta[1]
        # upper packet sizes 2L-4-i, i >= 0  <= P
        assert 2 * L - 4 <= P
        if l >= L:
            N = l + 1
            if N <= 3 * L:
                idx = N - L
                assert 0 <= idx <= N - 1 and L + idx == N
                paths = [N]
            else:
                a = (N - L) // 2
                assert a >= L and N - a >= L + a
                i1, i2 = a - L, N - a - L
                assert 0 <= i1 <= a - 1 and a <= i2 <= N - 1
                assert L + i1 == a and L + i2 == N - a
                paths = [a, N - a]
            assert all(2 * p <= w + 2 for p in paths)
    # --- choice of k (3.2)
    k = nearest(2 * H, 2 * w - 1)
    assert abs(k * (2 * w - 1) - 2 * H) <= 2 * w - 1
    # --- q (3.3), same for both sides
    g = Q // 15  # blocks per group
    q = -(-3 * k // 4)
    q = -(-q // g) * g
    assert q % g == 0 and 4 * q >= 3 * k and 15 * q < T
    b = k - q
    assert b >= Q - 1
    groups_other = (T - 15 * q) // Q
    assert (T - 15 * q) % Q == 0
    out = []
    for d in (0, 1):
        n1 = k * w - H - delta[d]
        n0 = k - n1
        assert n0 * w + n1 * (w - 1) == H + delta[d]
        assert n0 > 0 and n1 > 0 and b <= n0 and b <= n1
        assert b + (n0 - b) + (n1 - b) == q
        # choose x in [0,b]: R1 = 15(n1-b) + 8b + x
        base = n1 * (w - 1) - 15 * (n1 - b) - 8 * b
        x = base % Q
        assert 0 <= x <= b
        R1 = 15 * (n1 - b) + 8 * b + x
        R0 = 15 * (n0 - b) + 7 * b - x
        assert R0 + R1 == 15 * q
        D1 = n1 * (w - 1) - R1
        D0 = n0 * w - R0 - U[d]
        assert D1 % Q == 0 and D0 % Q == 0
        assert D0 + D1 == T - 15 * q
        assert D0 > 0 and D1 > 0
        # mass on side d: own blocks + other side's groups + incoming upper
        assert 15 * q + (D0 + D1) + U[d] == n0 * w + n1 * (w - 1)
        # demands (3.4): height 1 receivers: loads 15, 9 or 8; height 0: 15, 6, 7
        min_dem1 = (w - 1) - 15
        path_here = paths if d == 1 else []
        assert len(path_here) <= n0
        min_dem0 = w - 15 - (max(path_here) if path_here else 0)
        assert min_dem1 > 2 * P * P and min_dem0 > 2 * P * P
        # packets of two consecutive sizes
        for j, Dj, nj in ((0, D0, n0), (1, D1, n1)):
            gj = Dj // Q
            if L in DONOR:
                vec = DONOR[L][P - j]
                # each group: bottom four layers of a level-s subtree; check mass
                assert sum(cnt * (P - j - i) for i, cnt in enumerate(vec)) == Q
                c1, c2 = gj * vec[1], gj * vec[2]
                assert c1 >= nj * P and c2 >= nj * P, (w, l, d, j)
            else:
                # band from the induction: stacks at heights 0,1, sizes P-j, P-j-1,
                # at least 1/10 at each; stacks per group >= Q/(P-j)
                # => each height has >= gj*Q/(10(P-j)) packets
                assert gj * Q >= 10 * (P - j) * nj * P
        out.append((n0, n1, D0, D1))
    return dict(L=L, k=k, q=q, b=b, Q=Q)


def tails(w, L):
    c = w - L
    cand = {0, 1, 2, L - 2, L - 1, L, L + 1, 3 * L - 2, 3 * L - 1, 3 * L, 3 * L + 1,
            c - 2, c - 1, c // 2}
    return sorted(t for t in cand if 0 <= t < c)


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
    rng = random.Random(1)
    count = 0
    if mode in ('all', 'r1'):
        # every weight in [W, 2^20) with extreme tails, plus the band
        for w in range(W, 1 << 20):
            L = Lof(w)
            check(w)
            for t in tails(w, L):
                check(w, t)
                count += 1
            check(w, rng.randrange(w - L))
            count += 2
        print('range W..2^20-1 exhaustive in w:', count, 'instances OK', flush=True)
    if mode in ('all', 'r2'):
        ws = [1 << 20, (1 << 20) + 1, (1 << 46) - 1, (1 << 46) - 2]
        ws += [rng.randrange(1 << 20, 1 << 46) for _ in range(100000)]
        ws += [rng.randrange(1 << e, 1 << (e + 1)) for e in range(20, 46) for _ in range(200)]
        for w in ws:
            L = Lof(w)
            check(w)
            for t in tails(w, L):
                check(w, t)
            check(w, rng.randrange(w - L))
            count += 1
        print('range 2^20..2^46-1 sampled:', len(ws), 'weights OK', flush=True)
    if mode in ('all', 'r3'):
        ws = [1 << 46, (1 << 46) + 1]
        for e in list(range(46, 400)) + [8191, 8192, 8193, 8194, 9000, 20000]:
            ws += [(1 << e) - 1, 1 << e, (1 << e) + 1, rng.randrange(1 << e, 1 << (e + 1))]
        for w in ws:
            if w < 1 << 46:
                continue
            L = Lof(w)
            check(w)
            for t in tails(w, L):
                check(w, t)
            check(w, rng.randrange(w - L))
        print('range >= 2^46 sampled:', len(ws), 'weights OK', flush=True)
    print('ASYM PASS')


if __name__ == '__main__':
    main()
