"""Tests of the model, of the lemma and of the numbers in the paper, with planted errors that must be noticed.
These are tests; the computer part of the proof is proof.py. Exact arithmetic. Written by the session that wrote the paper."""
import random
import sys
from itertools import product
from baccara import *
from proof import one, tail, sign, Failed, START, DEG

rnd = random.Random(1)


def ok(cond, what):
    if not cond:
        print("ERROR:", what)
        sys.exit(1)


def same_as_play(d, dat, rounds):
    """Compares the data with the game played card by card, for random pure strategies."""
    u, D, W, c = dat
    for _ in range(rounds):
        x = [rnd.randrange(2) for _ in FIVE]
        y = {l: rnd.randrange(2) for l in SQUARES}
        xs = {h for h, e in zip(FIVE, x) if e}
        ys = lambda j, k: y[(j, k)]
        full = play(d, xs, ys)
        player0 = play(d, set(), ys)
        banker0 = play(d, xs, lambda j, k: 0)
        g = [c[h] - sum(D[l][h] for l in SQUARES if y[l]) for h in range(5)]
        if player0[0] - full[0] != sum(x[h] * g[h] for h in range(5)):
            return False
        for e, M in ((0, D), (1, W)):
            if full[e] - banker0[e] != sum(u[l][e] + sum(M[l][h] for h in range(5) if x[h]) for l in SQUARES if y[l]):
                return False
    return True


# formulas and tables printed by S. N. Ethier and J. Lee
def p_paper(d, a):
    if d == 1:
        return (4 + 203 * a) / (2 * (38 - 21 * a))
    return ((12 * d - 1) * (16 * d * d - 14 * d + 1) + 8 * a * d * (112 * d * d - 24 * d + 1)) / (32 * d * d * (11 * d - 1) - 16 * d * d * a * (12 * d - 1))


NUM = {61: (92160, -120128, 26336, -2000, 47), 62: (91776, -119968, 26320, -2000, 47), 63: (91904, -119680, 26064, -1932, 41),
       64: (91648, -119488, 26032, -1932, 41), 65: (91520, -119520, 26048, -1932, 41)}


def q_paper(e, d):
    if isinstance(e, F):
        return e
    return F(sum(z * d ** (4 - i) for i, z in enumerate(NUM[e])), 256 * d * d * (11 * d - 1) * (52 * d - 5))


T7 = {1: [("SSDSD-SSSSDD-SSSSS-SSSSSM-DDDSDD", F(4519, 10716)), ("SSDDD-SSSSDD-SSSSS-SSSSSM-DDDSDD", F(3991, 10716))],
      2: [("SSSSS-SSSSDD-DSSDD-MSSSSD-DDDSDD", F(17431, 64512)), ("SSSSS-SSSSDD-DSSSD-MSSSSD-DDDSDD", F(192637, 709632)),
          ("SSSSS-SSSSDD-SSSSD-MSSSSD-DDDSDD", F(65407, 236544))]}
ROW = {61: "SSSSS-SSSSSS-DSSDD-MSSSSD-DDDDDD", 62: "SSSSS-SSSSSS-DSSDD-MSSSSD-DDDSDD", 63: "SSSSS-SSSSSS-DDSDD-MSSSSD-DDDDDD",
       64: "SSSSS-SSSSSS-DDDDD-MSSSSD-DDDDDD", 65: "SSSSS-SSSSSS-DDSDD-MSSSSD-DDDSDD"}
for d_, es in {3: [62], 4: [61, 62], 5: [61, 62], 6: [61, 62], 7: [61, 62], 8: [63, 61, 62], 9: [64, 63, 61, 62], 10: [64, 63, 65], 11: [64, 63, 65]}.items():
    T7[d_] = [(ROW[e], e) for e in es]
T7[12] = [(ROW[64], 64), ("SSSSS-SSSSSS-DDDDD-MSSSSD-DDDSDD", F(1689974681, 2989264896))]
BETA = {1: ["0.0655294"], 2: ["0.0046904", "0.0281623"], 3: [], 4: ["0.0120709"], 5: ["0.0392263"], 6: ["0.0569147"], 7: ["0.0693518"],
        8: ["0.0244435", "0.0785740"], 9: ["0.0056651", "0.0763202", "0.0856851"], 10: ["0.0544215", "0.0913356"], 11: ["0.0932285", "0.0959335"], 12: ["0.0997480"]}


def pattern(y, star):
    return "-".join("".join("M" if (j, k) == star else "SD"[y[(j, k)]] for j in HANDS if sum(j) % 10 == t) for t, k in ((3, 8), (4, 1), (5, 4), (6, NONE), (6, 6)))


def table5(l):                               # Table 5 of the paper by Ethier and Lee; * = see Table 7
    t = sum(l[0]) % 10
    return "D" if t <= 2 else {3: "DDDDDDDD*DD", 4: "S*DDDDDDSSD", 5: "SSSS*DDDSSD", 6: "SSSSSS*DSS*", 7: "S" * 11}[t][l[1]]


def tables(d, res):
    star, free, ex, cells = res
    return (len(cells) == len(T7[d]) and ["%.7f" % iv[0] for iv, _ in ex] == BETA[d]
            and all(pattern(y, star) == s and q == q_paper(e, d) for (y, q, _), (s, e) in zip(cells, T7[d]))
            and all(table5(l) in ("*", "SD"[y[l]]) for y, _, _ in cells for l in y))


def p_of(dat, star, a):
    (a0, a1), (b0, b1) = line(*dat[:3], star)
    return -(a0 + a * a1) / (b0 + a * b1)


# the lemma on small random games: 2 hands of Player, 3 squares of Banker, all equilibria by brute force
def solve(A, b):
    n = len(b)
    M = [[F(z) for z in r] + [F(t)] for r, t in zip(A, b)]
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i]), None)
        if p is None:
            return None
        M[i], M[p] = M[p], M[i]
        M[i] = [z / M[i][i] for z in M[i]]
        for r in range(n):
            if r != i:
                M[r] = [z - M[r][i] * t for z, t in zip(M[r], M[i])]
    return [r[-1] for r in M]


def equilibria(u, n, c, D):
    """all equilibria of a generic additive game; None if the game is degenerate"""
    out = []
    for sx in product((0, 1, None), repeat=2):
        for sy in product((0, 1, None), repeat=3):
            mx, my = [h for h in range(2) if sx[h] is None], [l for l in range(3) if sy[l] is None]
            if len(mx) != len(my):
                continue
            xs = solve([[n[l][h] for h in mx] for l in my], [-u[l] - sum(n[l][h] * sx[h] for h in range(2) if h not in mx) for l in my])
            ys = solve([[D[l][h] for l in my] for h in mx], [c[h] - sum(D[l][h] * sy[l] for l in range(3) if l not in my) for h in mx])
            if xs is None or ys is None:
                return None
            x, y = list(sx), list(sy)
            for h, v in zip(mx, xs):
                x[h] = v
            for l, v in zip(my, ys):
                y[l] = v
            if not all(0 <= z <= 1 for z in x + y):
                continue
            G = [u[l] + sum(n[l][h] * x[h] for h in range(2)) for l in range(3)]
            g = [c[h] - sum(D[l][h] * y[l] for l in range(3)) for h in range(2)]
            if any(G[l] == 0 for l in range(3) if l not in my) or any(g[h] == 0 for h in range(2) if h not in mx):
                return None
            if all((G[l] > 0) == (y[l] == 1) for l in range(3) if l not in my) and all((g[h] > 0) == (x[h] == 1) for h in range(2) if h not in mx):
                out.append((x, y))
    return out


def lemma_test(games, noise):
    used = several = bad_without = 0
    for _ in range(games):
        D = [[rnd.randint(-9, 9) for _ in range(2)] for _ in range(3)]
        r = [rnd.randint(1, 4) for _ in range(3)]
        n = [[r[l] * D[l][h] + rnd.randint(-noise, noise) for h in range(2)] for l in range(3)]
        u = [rnd.randint(-15, 15) for _ in range(3)]
        c = [rnd.randint(-9, 9) for _ in range(2)]
        eq = equilibria(u, n, c, D)
        if eq is None:
            continue
        several += len(eq) > 1
        for x, y in eq:
            for h0 in range(2):
                if not all(D[l][h0] * n[l][h0] > 0 for l in range(3)) or not any(0 < z < 1 for z in y):
                    continue
                h = 1 - h0
                E = sum(abs(D[l][h] - F(D[l][h0], n[l][h0]) * n[l][h]) for l in range(3))
                if E < abs(c[h] - sum(D[l][h] * y[l] for l in range(3))):
                    used += 1
                    ok(all(e[0] == x for e in eq), "the lemma fails for a small game")
                else:
                    bad_without += len(eq) > 1
    return used, several, bad_without


def caught(f, *a, **k):
    try:
        f(*a, **k)
    except Failed:
        return True
    return False


# ---------------------------------------------------------------- tests
dats = {d: data(d) for d in range(1, START + DEG + 1)}
for d in (1, 2, 6, 13):
    ok(same_as_play(d, dats[d], 2), "data differ from the game, d=%d" % d)
print("payoff data = game dealt card by card, d = 1, 2, 6, 13")

res = {d: one(d, dat=dats[d]) for d in range(1, START + DEG + 1)}
ok(all(tables(d, res[d]) for d in T7), "Table 7")
ok(sum(len(res[d][2]) for d in range(1, 13)) == 17, "number of exceptional pairs")
t = tail([dats[d] for d in range(START, START + DEG + 1)])
for i, d in enumerate(range(START, START + DEG + 1)):
    s, _, ex, cells = res[d]
    ok(not ex and s == t[0] and {l: v for l, v in cells[0][0].items()} == t[2] and cells[0][1] == t[3][i] == q_paper(64, d), "d=%d" % d)
    ok(pattern(t[2], t[0]) == ROW[64], "last row of Table 7")
print("Tables 5 and 7, the exceptional values and q of Ethier and Lee: all rows agree (d >= 13: at 19 values of d, degree <= 10)")
ok(all(p_of(dats[d], res[d][0], a) == p_paper(d, a) for d in dats for a in (F(0), F(1, 20), F(1, 10))), "p")
ok(all((160 * d**3 + 152 * d**2 - 26 * d + 1) * 34 > 5 * (1088 * d**3 - 208 * d**2 + 8 * d)
       and p_paper(d, F(160 * d**3 + 152 * d**2 - 26 * d + 1, 1088 * d**3 - 208 * d**2 + 8 * d)) == 1 for d in range(2, 32)), "p = 1")
print("p of Ethier and Lee, (54) and (55): agrees (three values of alpha, 31 values of d)")

big = data(1000)
ok(q_paper(64, 1000) == one(1000, dat=big)[3][0][1], "d=1000")
print("one more direct check: d = 1000")

a = F(1, 20)
print("six decks, five percent: p = %s = %.6f, q = %s = %.6f" % (p_paper(6, a), p_paper(6, a), res[6][3][0][1], res[6][3][0][1]))

# the 2 x 4 matrix for d = 6
star, _, ex, cells = res[6]
other = ex[0][1]
y = {l: v for l, v in cells[0][0].items()}
rows = []
for xs in ({(0, 5), (6, 9), (7, 8)}, {(0, 5), (1, 4), (6, 9), (7, 8)}):
    r = []
    for e in product((0, 1), repeat=2):
        z = dict(y)
        z[star], z[other] = e
        r.append(-F(play(6, xs, lambda j, k: z[(j, k)])[0], norm(6)))
    rows.append(r)
P = 1525814595305
printed = [[F(-3953411487, 305162919061), F(-19769569403, P), F(-19423187963, P), F(-1765972721, 138710417755)],
           [F(-3878240147, 305162919061), F(-1939185798, P), F(-19782952383, P), F(-19783609631, P)]]
diff = [(i, j) for i in range(2) for j in range(4) if rows[i][j] != printed[i][j]]
ok(diff == [(1, 1)] and rows[1][1] == F(-19391857983, P), "matrix")
print("2 x 4 matrix for d = 6: seven entries as printed; (D, SD) is -19391857983/%d" % P)
v = [rows[0][j] - rows[1][j] for j in range(4)]        # (star, other) = SS, SD, DS, DD
qs = [v[i] / (v[i] - v[j]) for i, j in ((0, 2), (0, 3), (1, 2), (1, 3))]
ok(qs == [F(18792835, 36781056), F(3758567, 7337664), F(18885571, 36873792), F(18885571, 36781056)], "four strategies")
q0, q1 = cells[1][1], cells[0][1]                       # q with S and with D at the other square
ok(qs == [q0, q0 / (1 + q0 - q1), q1 / (1 + q1 - q0), q1], "formula for the four strategies")
ok(v[0] < 0 and v[1] < 0 and v[2] > 0 and v[3] > 0, "two and two")
m = [(1 - q) * rows[0][i] + q * rows[0][j] for q, (i, j) in zip(qs, ((0, 2), (0, 3), (1, 2), (1, 3)))]
print("the four strategies of support two for d = 6: as printed; Player's payoff there: " + ", ".join("%.9f" % z for z in m))

r = lemma_test(15000, 3), lemma_test(15000, 40)
ok(r[0][0] > 300 and r[1][2] > 0, "lemma test is empty")
print("lemma on 30000 random games with 2 x 3 choices, all equilibria by brute force: used %d times, no exception;" % (r[0][0] + r[1][0]))
print("  %d games have several equilibria, and for %d of these equilibria only the inequality of the lemma fails" % (r[0][1] + r[1][1], r[0][2] + r[1][2]))

# Model B2: one coordinate of Player
def b2(d_list):
    """signs of D and n = D - alpha W at alpha = 1/10, for the free squares of Model B2; corners in x and alpha"""
    out = {}
    for l in SQUARES:
        rows_ = []
        for d in d_list:
            u, D, W, _ = dats[d]
            S, V = sum(D[l]), sum(W[l])
            b0, b1 = 10 * u[l][0], 10 * u[l][0] - u[l][1]
            rows_.append((b0, b0 + 10 * S, b1, b1 + 10 * S - V, S, 10 * S - V))
        out[l] = list(zip(*rows_))
    return out


for d in range(1, 13):
    for l, r in b2([d]).items():
        ok(min(z[0] for z in r[:4]) > 0 or max(z[0] for z in r[:4]) < 0 or r[4][0] * r[5][0] > 0, "B2")
free2 = 0
for l, r in b2(range(START, START + 7)).items():
    if {sign(list(z), 6) for z in r[:4]} not in ({1}, {-1}):
        free2 += 1
        ok(sign(list(r[4]), 6) in (1, -1) and sign(list(r[4]), 6) == sign(list(r[5]), 6), "B2, all d")
print("Model B2: sign condition of the lemma holds for d = 1..12 and for all d >= 13 (%d free squares)" % free2)

# beyond ten percent (the remark in the paper: computed only)
for d in range(2, 41):
    one(d, top=F(5, 34), dat=dats.get(d))
for d in (60, 100, 1000):
    one(d, top=F(5, 34), dat=big if d == 1000 else None)
one(1, top=F(11, 100), dat=dats[1])
print("computed only: same form and unique up to alpha = 5/34 for d = 2..40, 60, 100, 1000, and up to 0.11 for d = 1")

# ---------------------------------------------------------------- planted errors
bad = 0
for e in ("tens", "sign", "commission"):
    ok(not same_as_play(2, data(2, e), 1), "planted error not noticed: " + e)
    bad += 1
ok(not tables(6, one(6, dat=data(5))), "planted: wrong number of decks")
ok(caught(one, 6, dat=dats[6], weights=False), "planted: no weights")
ok(caught(one, 1, dat=dats[1], star=((0, 6), NONE)), "planted: wrong mixing square for d=1")
ok(caught(one, 6, dat=dats[6], top=F(1, 5)), "planted: twenty percent")
ok(caught(tail, [dats[d] for d in range(12, 12 + DEG + 1)]), "planted: tail from d=12")
ok(caught(tail, [dats[d] for d in range(START, START + 7)]), "planted: too few values")
ok(sign([(d - 100) ** 2 - 1 for d in range(START, START + 3)], 2) is None, "planted: polynomial negative at d=100")
swapped = dict(cells[1][0])                  # the Banker strategy of the second interval, used in the first one
al = F(1, 20)
lq = quadratic(line(*dats[6][:3], other), line(*dats[6][:3], star))
ok((lq[0] + al * lq[1] + al * al * lq[2] > 0) != swapped[other], "planted: wrong interval")
ok(rows[1][1] != printed[1][1], "planted: misprinted entry")
bad += 8
print("planted errors noticed: %d of 11" % bad)
print("ALL TESTS PASS")
