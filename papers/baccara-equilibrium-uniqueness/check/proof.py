"""The computer part of the proof: conditions (A) to (E) of Section 4 of the paper, for d = 1..12 one by one (function one) and
for all d >= 13 at once (function tail). Exact integers and fractions only. A failed condition raises Failed."""
import sys
from math import isqrt, gcd
from baccara import *


class Failed(Exception):
    pass


def need(ok, what):
    if not ok:
        raise Failed(what)


def roots_in(q, top, irrational=True):
    """Isolating intervals for the roots of q[0] + q[1] a + q[2] a^2 in [0, top]; the roots are simple and inside."""
    f = lambda a: q[0] + a * (q[1] + a * q[2])
    pts = [F(0), top]
    if q[2] and 0 < F(-q[1], 2 * q[2]) < top:
        pts.insert(1, F(-q[1], 2 * q[2]))
    need(all(f(a) != 0 for a in pts), "root at an end or double root")
    out = []
    for a, b in zip(pts, pts[1:]):
        if (f(a) > 0) != (f(b) > 0):
            disc = q[1] ** 2 - 4 * q[0] * q[2]
            need(not irrational or isqrt(disc) ** 2 != disc, "rational root")
            up = f(b) > 0
            for _ in range(60):
                m = (a + b) / 2
                need(f(m) != 0, "rational root")
                if (f(m) > 0) == up:
                    b = m
                else:
                    a = m
            out.append((a, b))
    return out


def one(d, top=TOP, dat=None, weights=True, star=None):
    """All conditions for one d and all alpha in [0, top]. Returns star square, free squares, exceptional values, cells."""
    u, D, W, c = dat or data(d)
    star = star or ((8, 8) if d == 1 else (0, 6), NONE)
    fixed, free = {}, []
    # (A) free squares: the gain has no constant strict sign on Player's cube and [0, top]
    for l in SQUARES:
        v = []
        for a in (F(0), top):
            n = [D[l][h] - a * W[l][h] for h in range(5)]
            b = u[l][0] - a * u[l][1]
            v += [b + sum(min(z, 0) for z in n), b + sum(max(z, 0) for z in n)]
        if min(v) > 0:
            fixed[l] = 1
        elif max(v) < 0:
            fixed[l] = 0
        else:
            free.append(l)
            # (B) equal signs at h0
            need(D[l][H0] * (D[l][H0] - top * W[l][H0]) > 0, "(B) at " + name(l))
    # (C) the mixing square: 0 < p < 1, and gain increasing in s
    need(star in free, "(C) star not free")
    ls = line(u, D, W, star)
    for a in (F(0), top):
        lo = ls[0][0] + a * ls[0][1]
        need(lo < 0 < lo + ls[1][0] + a * ls[1][1], "(C)")
    # signs of the other free squares at x*
    quad = {l: quadratic(line(u, D, W, l), ls) for l in free if l != star}
    ex = sorted((iv, l) for l in quad for iv in roots_in(quad[l], top))
    need(all(r[0][1] < s[0][0] for r, s in zip(ex, ex[1:])), "roots not separated")
    # error sums, largest at alpha = top
    err = [F(0)] * 5
    for l in free:
        n0 = D[l][H0] - top * W[l][H0]
        w = F(D[l][H0]) / n0 if weights else F(1)
        for h in range(5):
            err[h] += abs(D[l][h] - w * (D[l][h] - top * W[l][h]))
    need(err[H0] == 0, "weights do not remove the coordinate h0")
    cuts = [F(0)] + [z for iv, _ in ex for z in iv] + [top]
    cells = []
    for i in range(0, len(cuts), 2):
        m = (cuts[i] + cuts[i + 1]) / 2
        y = dict(fixed)
        for l, q in quad.items():
            y[l] = int(q[0] + m * (q[1] + m * q[2]) > 0)
        g0 = [c[h] - sum(D[l][h] for l in y if y[l]) for h in range(5)]
        q = F(g0[H0], D[star][H0])
        need(0 < q < 1, "(D) q")
        g = [g0[h] - q * D[star][h] for h in range(5)]
        need(all(g[h] > 0 for h in DRAWS) and g[STANDS] < 0, "(D) sign of g")
        ratio = [err[h] / abs(g[h]) for h in range(5) if h != H0]
        need(max(ratio) < 1, "(E)")
        cells.append((y, q, ratio))
    return star, free, ex, cells


START, DEG = 13, 18


def sign(v, degree):
    """v = values at d = 13, 14, ... of a polynomial of degree <= degree. Returns 1 (-1) if Newton's differences at 13 prove
    that it is positive (negative) for all integers d >= 13: p(13+t) = sum_k Delta^k p(13) binom(t,k). Otherwise None."""
    need(len(v) > degree, "too few values")
    v = v[:degree + 1]
    diff = []
    while v:
        diff.append(v[0])
        v = [b - a for a, b in zip(v, v[1:])]
    if diff[0] > 0 and min(diff) >= 0:
        return 1
    if diff[0] < 0 and max(diff) <= 0:
        return -1
    return None


def tail(dats, tenth=1):
    """All conditions for all d >= 13 and 0 <= alpha <= tenth/10. dats = data(13), ..., data(31)."""
    R = range(len(dats))
    star = ((0, 6), NONE)
    fixed, free = {}, []
    for l in SQUARES:                                                                      # (A)
        s = set()
        for a in (0, tenth):
            v = [corners(*dats[i][:3], l, a) for i in range(7)]
            s |= {sign([v[i][e] for i in range(7)], 6) for e in range(32)}
        if s == {1}:
            fixed[l] = 1
        elif s == {-1}:
            fixed[l] = 0
        else:
            free.append(l)
    need(star in free, "(C) star not free")
    N = {l: [10 * dats[i][1][l][H0] - tenth * dats[i][2][l][H0] for i in R] for l in free}  # 10 n at alpha = tenth/10
    D0 = {l: [dats[i][1][l][H0] for i in R] for l in free}
    sg = {l: sign(D0[l], 6) for l in free}
    need(all(sg[l] in (1, -1) and sign(N[l], 6) == sg[l] for l in free), "(B)")
    ln = {l: [line(*dats[i][:3], l) for i in R] for l in free}
    for a in (0, tenth):                                                                   # (C)
        lo = [10 * s[0][0] + a * s[0][1] for s in ln[star]]
        hi = [z + 10 * s[1][0] + a * s[1][1] for z, s in zip(lo, ln[star])]
        need(sign(lo, 6) == -1 and sign(hi, 6) == 1, "(C)")
    y = dict(fixed)
    for l in free:
        if l != star:                       # Bernstein coefficients (times 2 and powers of 10) of the quadratic on [0, tenth/10]
            q = [quadratic(ln[l][i], ln[star][i]) for i in R]
            b = [[z[0] for z in q], [20 * z[0] + tenth * z[1] for z in q],
                 [100 * z[0] + 10 * tenth * z[1] + tenth * tenth * z[2] for z in q]]
            s = {sign(v, 12) for v in b}
            need(s in ({1}, {-1}), "sign at " + name(l))
            y[l] = int(s == {1})
    g0 = [[dats[i][3][h] - sum(dats[i][1][l][h] for l in y if y[l]) for i in R] for h in range(5)]
    need(sg[star] == 1 and sign(g0[H0], 6) == 1 and sign([a - b for a, b in zip(g0[H0], D0[star])], 6) == -1, "(D) q")
    # G_h = D_*,h0 g_h(y*), degree 12
    G = [[D0[star][i] * g0[h][i] - g0[H0][i] * dats[i][1][star][h] for i in R] for h in range(5)]
    need(all(sign(G[h], 12) == 1 for h in DRAWS) and sign(G[STANDS], 12) == -1, "(D) sign of g")
    # (E): e_lh <= kappa |g_h(y*)| for each free l, that is |num| <= kappa den, both of degree 18; the sum of the kappas is < 1
    bound = []
    for h in range(5):
        if h == H0:
            continue
        tot = F(0)
        for l in free:
            num = [tenth * (dats[i][2][l][h] * D0[l][i] - dats[i][1][l][h] * dats[i][2][l][H0]) * D0[star][i] for i in R]
            den = [abs(N[l][i] * G[h][i]) for i in R]       # both factors have a certified constant sign
            if not any(num):
                continue
            k = max(F(abs(a), b) for a, b in zip(num, den))
            for _ in range(40):                              # any rational kappa that passes the sign test is fine
                k = F(int(k * F(21, 20) * 10 ** 7) + 1, 10 ** 7)
                if all(sign([k.numerator * b + e * k.denominator * a for a, b in zip(num, den)], DEG) == 1 for e in (1, -1)):
                    break
            else:
                raise Failed("(E) no kappa at " + name(l))
            tot += k
        need(tot < 1, "(E)")
        bound.append(tot)
    q = [F(a, b) for a, b in zip(g0[H0], D0[star])]
    return star, free, y, q, bound


def main():
    print("d = 1, ..., 12: all conditions hold for all alpha in [0, 1/10]")
    count = 0
    for d in range(1, 13):
        star, free, ex, cells = one(d)
        count += len(ex)
        print(" d=%d: %d free squares, Banker mixes at %s, error/gain <= %.4f" % (d, len(free), name(star), max(max(r) for _, _, r in cells)))
        for i, (_, q, _) in enumerate(cells):
            print("    q = %s" % q + ("" if i == len(ex) else "   up to alpha = %.7f (irrational), other square %s" % (ex[i][0][0], name(ex[i][1]))))
    print("exceptional pairs (d, alpha): %d" % count)
    star, free, y, q, bound = tail([data(d) for d in range(START, START + DEG + 1)])
    print("all d >= 13: all conditions hold for all alpha in [0, 1/10]")
    print(" %d free squares, Banker mixes at %s, no exceptional alpha" % (len(free), name(star)))
    print(" error/gain at (0,5), (2,3), (6,9), (7,8) <= " + ", ".join("%.5f" % b for b in bound))
    print("PROOF CONDITIONS HOLD")


if __name__ == "__main__":
    try:
        main()
    except Failed as e:
        print("FAILED:", e)
        sys.exit(1)
