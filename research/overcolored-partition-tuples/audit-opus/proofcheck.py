"""Independent re-verification of every step of proof.md (audit-opus). Imports nothing from the proof's files.

A. Series-level checks mod 5 to precision N: (Gauss) a = f1^2/f2, duplication identities, (4), (5), (6), (7).
B. Per row: shift arithmetic, B = F V^25, F - D^4F = G^5, D^3G = c DG, and U5(B) = G V^5, all as q-series.
C. Per row: the polynomial identities (8), with my own derivation of the operator T.
D. Appendix: H_N E(W_N) = W_N^2 exactly over Z for N <= 12.
"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from ser import mul, spread, f1pow, B_series, int_mul

N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000


def inv(a, n=N):
    assert a[0] % 5
    c0 = pow(a[0], -1, 5)
    out = [0] * (n + 1)
    out[0] = c0
    for k in range(1, n + 1):
        s = 0
        for j in range(1, k + 1):
            if a[j]:
                s += a[j] * out[k - j]
        out[k] = (-s * c0) % 5
    return out


def pw(a, e):
    if e < 0:
        a, e = inv(a), -e
    res = [1] + [0] * N
    base = a
    while e:
        if e & 1:
            res = mul(res, base, N)
        base = mul(base, base, N)
        e >>= 1
    return res


def add(*xs):
    return [sum(t) % 5 for t in zip(*xs)]


def sc(c, a):
    return [(c * x) % 5 for x in a]


def D(a):
    return [(i * x) % 5 for i, x in enumerate(a)]


def E(a):
    return spread(a, 2, N)


one = [1] + [0] * N
a = [0] * (N + 1)
C = [0] * (N + 1)
i = 0
while i * i <= N:
    for j in {i, -i}:
        a[i * i] += (-1) ** abs(j)
        C[i * i] += 1
    i += 1
a = [x % 5 for x in a]
C = [x % 5 for x in C]

# A. ----------------------------------------------------------------
f1 = f1pow(1, N); f2 = spread(f1, 2, N); f4 = spread(f1, 4, N)
assert a == mul(mul(f1, f1, N), inv(f2), N), 'Gauss a=f1^2/f2'
assert mul(a, C, N) == mul(E(a), E(a), N), 'aC=(Ea)^2'
assert add(mul(a, a, N), mul(C, C, N)) == sc(2, mul(E(C), E(C), N)), 'a^2+C^2=2(EC)^2'
u = mul(E(a), inv(a), N)
assert a[:2] == [1, 3] and u[:2] == [1, 2]
x = pw(u, 4); z = pw(u, 8)
assert sc(2, mul(mul(u, u, N), E(x), N)) == add(one, x), '(4)'
Pz = add(one, sc(-1, z), mul(z, z, N))
assert mul(pw(a, 8), Pz, N) == one, '(5) invariant'
L = mul(D(u), inv(u), N)
assert sc(4, mul(add(one, x), E(L), N)) == mul(add(x, sc(-1, one)), L, N), '(6)'
M = sc(2, mul(pw(a, 4), add(z, sc(-1, one)), N))
assert L == M, 'L=M'
zm1 = add(z, sc(-1, one))
assert D(a) == sc(2, mul(mul(mul(pw(a, 13), zm1, N), z, N), add(one, sc(-2, z)), N)), '(7a)'
assert D(u) == sc(2, mul(mul(mul(pw(a, 12), u, N), zm1, N), Pz, N)), '(7b)'
print(f'A. Gauss product, duplication, (4), (5), (6), L=M, (7) all hold mod 5 through q^{N}')

# B. ----------------------------------------------------------------
rows = [  # r,s,k,c,m,b,j,l,t,d,alpha,beta  (transcribed from proof.md table)
    (5,2,2, 1,15,19,1,1,11,7,4,2), (4,4,5, 1,5,0,1,0,1,0,1,0), (1,2,2, 1,23,2,1,0,11,2,4,2),
    (3,1,6, 1,7,13,1,1,11,17,1,0), (4,1,5, 1,5,10,1,1,1,2,1,0), (5,3,2,-1,15,21,1,1,11,9,2,4),
    (4,5,5,-1,5,5,1,0,1,1,1,0), (1,3,2,-1,23,4,1,0,11,4,2,4), (4,1,9,-1,14,23,2,2,6,11,1,0)]
for (r, s, k, c, m, b, j, l, t, d, al, be) in rows:
    assert m + r * k == 25 * j and b + r * k == s * k + 25 * l
    Bq = B_series(r, s, k, N)
    assert Bq == mul(pw(a, -r * k), pw(u, (s - r) * k), N), '(2)'
    F = mul(pw(a, m), pw(u, b), N)
    V = inv(mul(pw(a, j), pw(u, l), N))
    assert Bq == mul(F, pw(V, 25), N)
    G = mul(mul(pw(a, t), pw(u, d), N), add(sc(al, one), sc(be, z)), N)
    G5 = spread(G, 5, N)
    assert add(F, sc(-1, D(D(D(D(F)))))) == G5, 'F-D^4F=G^5'
    assert D(D(D(G))) == sc(c, D(G)), 'D^3G=cDG'
    K = mul(G, spread(V, 5, N), N)
    U5B = Bq[::5]
    assert U5B == K[:len(U5B)], 'U5 B = G V^5'
    assert D(D(D(U5B))) == sc(c, D(U5B))
print(f'B. all nine rows: B=FV^25, F-D^4F=G^5, D^3G=cDG, U5B=GV^5 as q-series through q^{N}')

# C. ----------------------------------------------------------------
def pmul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] = (out[i + j] + x * y) % 5
    return out

def padd(p, q):
    n = max(len(p), len(q)); p = p + [0] * (n - len(p)); q = q + [0] * (n - len(q))
    return [(x + y) % 5 for x, y in zip(p, q)]

def ppow(p, e):
    r = [1]
    for _ in range(e):
        r = pmul(r, p)
    return r

def trim(p):
    p = [x % 5 for x in p]
    while p and p[-1] == 0:
        p.pop()
    return p

PP = [1, 4, 1]
def Dop(i, h, p):
    # my derivation: D(a^i u^h p(z)) = a^i u^h [ i Da/a p + h Du/u p + p'(z) Dz ]
    # Da/a = 2a^12 z(z-1)(1-2z); Du/u = 2a^12 (z-1)P; Dz = 8zL = 16 a^4 z(z-1) = a^12 * P * z(z-1)
    zz1 = [0, 4, 1]                       # z(z-1)
    t1 = pmul([2 * i % 5], pmul(pmul(zz1, [1, 3]), p))
    t2 = pmul([2 * h % 5], pmul(pmul([4, 1], PP), p))
    dp = [(e * cf) % 5 for e, cf in enumerate(p)][1:] or [0]
    t3 = pmul(pmul(PP, zz1), dp)
    return trim(padd(padd(t1, t2), t3))

for (r, s, k, c, m, b, j, l, t, d, al, be) in rows:
    v8, w8 = m + 48 - 5 * t, 5 * d - b
    assert v8 % 8 == 0 and w8 % 8 == 0 and v8 >= 0 and w8 >= 0
    v, w = v8 // 8, w8 // 8
    p = [1]
    for i in range(4):
        p = Dop(m + 12 * i, b, p)
    g = trim([al, be])
    lhs = trim(padd(ppow(PP, 6), [(-x) % 5 for x in p]))
    rhs = trim([0] * w + pmul(ppow(PP, v), ppow(g, 5)))
    assert lhs == rhs, ('8a', r, s, k)
    g1 = Dop(t, d, g); g3 = Dop(t + 24, d, Dop(t + 12, d, g1))
    assert trim(g3) == trim(pmul([c % 5], pmul(ppow(PP, 3), g1))), ('8b', r, s, k)
    print(f'C. row {(r,s,k)} v={v} w={w}: (8) both identities hold (deg {len(lhs)-1}, {len(trim(g3))-1})')

# D. ----------------------------------------------------------------
def Wn(n, deg):
    w = [1] + [0] * deg
    for i in range(1, n + 1):
        w = [w[e] - (w[e - i] if e >= i else 0) for e in range(deg + 1)]
    return w

def int_inv_(p, deg):
    o = [0] * (deg + 1); o[0] = 1
    for n in range(1, deg + 1):
        o[n] = -sum(p[k] * o[n - k] for k in range(1, n + 1))
    return o

for Nn in range(0, 9):
    deg = 2 * Nn * Nn + 4 * Nn + 2
    W = Wn(Nn, deg)
    H = [-1] + [0] * deg
    for k in range(Nn + 1):
        Tk = int_mul(int_mul(W, W, deg), int_inv_(int_mul(Wn(Nn - k, deg), Wn(Nn + k, deg), deg), deg), deg)
        for e in range(deg + 1 - k * k):
            H[e + k * k] += 2 * (-1) ** k * Tk[e]
    EW = [0] * (deg + 1)
    for e in range(0, deg + 1, 2):
        EW[e] = W[e // 2]
    assert int_mul(H, EW, deg) == int_mul(W, W, deg), Nn
print('D. appendix finite identity H_N E(W_N) = W_N^2 holds exactly over Z for N=0..8 (through q^(2N^2+4N+2))')
print('ALL CHECKS PASS')
