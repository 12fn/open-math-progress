"""Independent re-check of upper.txt / lower.txt (audit-opus).

Own code path: numpy for the legality mask (derived geometrically, not from
their combinatorial test), Python ints / object arrays for exact sums.
"""
import numpy as np
from fractions import Fraction
import random

D = './'


def load(name):
    with open(D + name) as f:
        hdr = list(map(int, f.readline().split()))
        data = np.array(f.read().split(), dtype=np.int64)
    return hdr, data


def widths(m, k, a, b):
    return np.array([a if i % k < m % k else b for i in range(m)], dtype=np.int64)


def geom_legal_mask(m, k, p, offs=(0.2, 0.55, 0.9)):
    """legal[i,j,l] for word in increasing offset order, decided by actual
    positions at the given strictly increasing offsets, exact rationals via
    integer scaling (offsets scaled to integers /20)."""
    Z = np.concatenate([[0], np.cumsum(p)])
    span = Z[k]  # sum of first k widths
    # check periodicity => every k consecutive bins have same total
    assert all(Z[i + k] - Z[i] == span for i in range(m - k + 1))
    o = [int(round(x * 20)) for x in offs]
    pos = [20 * Z[:-1] + oo * p for oo in o]  # integer positions *20
    x = pos[0][:, None, None]; y = pos[1][None, :, None]; z = pos[2][None, None, :]
    mx = np.maximum(np.maximum(x, y), z); mn = np.minimum(np.minimum(x, y), z)
    return (mx - mn) >= 20 * span, Fraction(int(span), int(Z[-1]))


def main():
    # ---- upper
    (m, k, a, b, S, F), w = load('upper.txt')
    p = widths(m, k, a, b)
    W = w.reshape(m, m)
    L1, c1 = geom_legal_mask(m, k, p)
    L2, _ = geom_legal_mask(m, k, p, (0.05, 0.5, 0.95))
    L3, _ = geom_legal_mask(m, k, p, (0.45, 0.5, 0.55))
    assert (L1 == L2).all() and (L1 == L3).all(), "legality depends on offsets!"
    s = W[:, :, None] + W[:, None, :] + W[None, :, :]  # w_ij + w_il + w_jl
    print('upper m,k,a,b', m, k, a, b, 'c =', c1, float(c1), 'legal', int(L1.sum()),
          'min legal sum', int(s[L1].min()))
    pw = [int(x) for x in p]
    tot = sum(int(W[i, j]) * pw[i] * pw[j] for i in range(m) for j in range(m))
    print('upper weighted sum', tot, 'symmetric?', bool((W == W.T).all()))
    assert s[L1].min() >= 0 and tot < 0
    del s

    # ---- lower
    (m, k, a, b, S, F), w = load('lower.txt')
    p = widths(m, k, a, b)
    U, V, Wm = [w[t * m * m:(t + 1) * m * m].reshape(m, m) for t in range(3)]
    L, c2 = geom_legal_mask(m, k, p)
    for offs in [(0.05, 0.5, 0.95), (0.45, 0.5, 0.55), (0.1, 0.15, 0.9)]:
        assert (geom_legal_mask(m, k, p, offs)[0] == L).all()
    print('lower m,k,a,b', m, k, a, b, 'c =', c2, float(c2), 'legal', int(L.sum()))
    # amounts (before b^2 factor): F + max(0, U_ij + V_il + W_jl), slot order (1,2),(1,3),(2,3)
    P12 = np.zeros((m, m), dtype=object); P13 = np.zeros((m, m), dtype=object)
    P23 = np.zeros((m, m), dtype=object)
    for i in range(m):
        t = U[i][:, None] + V[i][None, :] + Wm  # [j,l]
        amt = np.where(L[i], F + np.maximum(t, 0), 0).astype(object)
        P12[i, :] = amt.sum(axis=1)
        P13[i, :] = amt.sum(axis=0)
        P23 += amt
    pw = np.array([int(x) for x in p], dtype=object)
    target = S * np.outer(pw, pw)
    bb = int(b) ** 2
    R = [target - bb * P for P in (P12, P13, P23)]
    L1err = sum(abs(int(x)) for Rm in R for x in Rm.ravel())
    print('lower L1 residual', L1err, ' F*b^2 =', F * bb, ' ratio', L1err / (F * bb))
    # consistency of one-slot marginals (needed by correction formula)
    print('slot1 marginal consistent:', all((R[0].sum(axis=1) - R[1].sum(axis=1)) == 0),
          'slot2:', all((R[0].sum(axis=0) - R[2].sum(axis=1)) == 0),
          'slot3:', all((R[1].sum(axis=0) - R[2].sum(axis=0)) == 0))
    print('c_low < c_up:', c2 < c1, ' c_low-5/18 =', c2 - Fraction(5, 18))

    # random-offset legality cross-check against the combinatorial claim
    rnd = random.Random(1)
    Z = np.concatenate([[0], np.cumsum(p)]); span = int(Z[k])
    bad = 0
    for _ in range(200000):
        i, j, l = rnd.randrange(m), rnd.randrange(m), rnd.randrange(m)
        o = sorted(rnd.random() for _ in range(3))
        xs = [Z[i] + o[0] * p[i], Z[j] + o[1] * p[j], Z[l] + o[2] * p[l]]
        if (max(xs) - min(xs) >= span) != bool(L[i, j, l]):
            bad += 1
    print('random-offset mismatches (lower grid):', bad)


main()
