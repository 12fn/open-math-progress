"""Independent re-implementation (from proof.md prose only) of the normalized key counts, the signed
boundary identity (1), the gluing telescoping, and the affine row equations / safety for the colour lists."""
import json, os
from collections import Counter
CD = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'cert')
def load(n): return json.load(open(os.path.join(CD, n + '.json')))

BND = {9: ([(0,0),(7,0),(18,2)], [(3,-1),(12,-1),(13,-1),(14,-2),(15,-1)]),
       15: ([(0,2),(2,2),(8,1),(12,0),(12,1)], [(10,-3),(12,-1)])}   # transcribed from proof.md table

def decode(res, d):
    """Return (D as affine in the family variable for parity h -> function h->(a,b) meaning a*var+b), offset o)."""
    if res == 9:
        k = (d + 150)//300; e = d - 300*k
        return k, e, 4*e - k
    k = (d + 300)//600; c = d - 600*k
    return k, c, 6*c - 5*k

def Dval(res, k, e, var, h):
    # residue 9: var=n, t=2n+h, D=k n+(1+2h)e ; residue 15: var=t, D=k t + c
    return k*var + (1+2*h)*e if res == 9 else k*var + e

def vval(res, var, h):
    return 36*var + 18*h + 9 if res == 9 else 18*var + 15
def Uval(res, var, h):
    return 10*var + 5*h + 3 if res == 9 else 5*var + 5

def keys_of(res, R):
    codes, m = R['base']
    N = len(codes)
    o = [decode(res, d)[2] for d in codes]
    q = codes.index(3603 if res == 9 else 3605)
    assert o[q] == 0
    out = []
    for p, rows in R['tiles']:
        T = []
        for i, j, l, c in rows:
            fold = codes[i] + codes[j] != codes[l]
            u = o[i] + m[i] - m[j]
            w = m[i] - m[l] - (o[l] if fold else 0)
            T += [(i, c), (j, c+u), (l, c+w)]
        out.append((p, rows, T))
    return N, q, o, out

def check_rows(res, R, var0, thresh_drop=0, hs=(0, 1)):
    codes, m = R['base']
    kk = [decode(res, d) for d in codes]
    for h in hs:
        for var in (var0, var0+1, var0+1000):   # affine: equality at two points => identity; check slope via far point
            D = [Dval(res, k, e, var, h) for k, e, _ in kk]
            v = vval(res, var, h); U = Uval(res, var, h) - thresh_drop
            assert len(set(D)) == len(D) and all(1 <= x <= v//2 for x in D), (res, h, var)
            assert D[codes.index(3603 if res == 9 else 3605)] == v//3
            for _, rows in R['tiles']:
                for i, j, l, c in rows:
                    if codes[i] + codes[j] == codes[l]: assert D[i] + D[j] == D[l], (i, j, l, var, h)
                    else: assert D[i] + D[j] + D[l] == v, (i, j, l, var, h)
                    assert D[l] >= U and D[i] < D[l] + 1
            # actual-colour congruence D_i == lambda*o_i  (mod any s | 2t+1 resp. 6t+5): check integer identity
            for (k, e, oi), Di in zip(kk, D):
                if res == 9: assert 4*Di == k*(2*(2*var+h)+1) + (1+2*h)*oi
                else: assert 6*Di == k*(6*var+5) + oi

def single(res, name, sing_expected):
    R = load(name)
    N, q, o, out = keys_of(res, R)
    assert len(out) == 1
    p, rows, T = out[0]
    red = Counter((a, b % p) for a, b in T)
    assert all(x == 1 for x in red.values()), name
    holes = {(a, b) for a in range(N) for b in range(p)} - set(red)
    assert all(a == q for a, b in holes) and len(holes) == sing_expected, (name, holes)
    return p, len(rows), holes

def joined(res, name, singles):
    R = load(name)
    N, q, o, out = keys_of(res, R)
    P, Q = BND[res]
    lists = {}
    for (p, rows, T), sing in zip(out, singles):
        Tp = Counter(T)
        for x in sing: Tp[x] += 1
        lhs = Tp + Counter(P) + Counter((a, b+p) for a, b in Q)
        rhs = Counter((a, b) for a in range(N) for b in range(p)) + Counter(Q) + Counter((a, b+p) for a, b in P)
        assert lhs == rhs, (name, p)
        lists[p] = Tp
    # brute-force the gluing lemma conclusion for many concatenations (independent of the telescoping proof)
    ps = sorted(lists)
    import itertools
    tested = 0
    for combo_len in range(1, 9):
        for combo in itertools.product(ps, repeat=combo_len):
            s = sum(combo)
            if s > 60: continue
            tot = Counter(); off = 0
            for p in combo:
                for (a, b), c in lists[p].items(): tot[(a, (b+off) % s)] += c
                off += p
            assert tot == Counter({(a, b): 1 for a in range(N) for b in range(s)}), (name, combo)
            tested += 1
    return ps, tested

print('res9 single 5:', single(9, 'nine_five', 2)[::2])
print('res9 single 11:', single(9, 'nine_eleven', 2)[::2])
print('res15 single 7:', single(15, 'fifteen_seven', 1)[::2])
print('res15 single 11:', single(15, 'fifteen_eleven', 2)[::2])
print('res15 single 17:', single(15, 'fifteen_seventeen', 2)[::2])
print('res15 single 5 (U-1):', single(15, 'fifteen_five', 2)[::2])
print('res9 join:', joined(9, 'nine_join', [[], [(15, 0)]]))
print('res15 join:', joined(15, 'fifteen_join', [[], [(6, 0)]]))
for nm in ('nine_five', 'nine_eleven', 'nine_join'):
    check_rows(9, load(nm), 3, hs=(0,))
    check_rows(9, load(nm), 7, hs=(1,))
for nm in ('fifteen_seven', 'fifteen_seventeen', 'fifteen_join'): check_rows(15, load(nm), 8, hs=(0,))
check_rows(15, load('fifteen_eleven'), 12, hs=(0,))
check_rows(15, load('fifteen_five'), 10, thresh_drop=1, hs=(0,))
print('affine row equations, safety, distinctness, colour congruences: OK')
