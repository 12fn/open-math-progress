"""Checks of the paper. Standard library only. Numbers are decimals with 60 to 400 digits; the tables and the statements on the
example with two groups are checked with interval arithmetic (every operation is rounded to the safe side).

usage: python3 check.py            all checks
       python3 check.py tables     prints the table of the paper
Notation as in the paper: b = beta/gamma, D_jk = sigma_j eta_k C_jk / N_k, e = D N, S = N - z (those never infected), L = D z.
"""
import os
import random
import sys
from decimal import Context, Decimal as Dec, ROUND_CEILING, ROUND_FLOOR, getcontext

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LN10 = Dec("2.302585092994")
LN2 = Dec("0.6931471805599453094172321215")


def need(ok, what):
    if not ok:
        print("ERROR:", what)
        sys.exit(1)


def digits(n):
    getcontext().prec = int(n)


def mul(D, x):
    return [sum((d * t for d, t in zip(row, x)), Dec(0)) for row in D]


def solve(N, D, v, b, eps):
    """S = N - z for the largest solution z: iteration from S = 0 upwards."""
    n, e, S = len(N), mul(D, N), [Dec(0)] * len(N)
    small = Dec(10) ** (12 - getcontext().prec)
    for _ in range(20000):
        L = [s - t for s, t in zip(e, mul(D, S))]
        T = [(N[j] - v[j]) * (-b * L[j]).exp() + v[j] * (-eps[j] * b * L[j]).exp() for j in range(n)]
        if max(abs(s - t) for s, t in zip(S, T)) < small:
            return T
        S = T
    need(False, "no convergence")


def greedy(N, a, V):
    """Formula (3) of Gavish and Katriel for the order of the index a."""
    v, rest = [Dec(0)] * len(N), V
    for j in sorted(range(len(N)), key=lambda j: a[j]):
        v[j] = min(N[j], rest)
        rest -= v[j]
    return v


class Quantities:
    """q, tau, M, g, h of Section 2, with weights w and factors eps_j that may depend on the group."""

    def __init__(self, N, D, b, eps, w):
        n = len(N)
        self.e = e = mul(D, N)
        self.a = a = [eps[j] * e[j] for j in range(n)]
        self.q = q = (-b * min(a) / 2).exp()
        self.tau = max(b * e[j] * (-(1 - q) * b * a[j]).exp() for j in range(n))
        self.fine = b * min(a) >= 2 * LN2 and self.tau < 1
        if self.fine:
            total = sum(s * t for s, t in zip(w, N))
            self.M = [w[k] + self.tau / (1 - self.tau) * total / N[k] for k in range(n)]
            self.g = [(-b * a[i]).exp() * (1 - (-(1 - eps[i]) * (1 - q) * b * e[i]).exp()) for i in range(n)]
            self.h = [(-(1 - q) * b * a[k]).exp() for k in range(n)]
            self.holds = all(w[i] * self.g[i] > self.M[k] * self.h[k] for i in range(n) for k in range(n) if a[i] < a[k])
        else:
            self.holds = False


def rnd(rng, lo, hi):
    return Dec(rng.randrange(10 ** 6)) / 10 ** 6 * (Dec(hi) - Dec(lo)) + Dec(lo)


def random_allocation(rng, N, V):
    order = list(range(len(N)))
    rng.shuffle(order)
    corner, v, rest = rng.random() < .4, [Dec(0)] * len(N), V
    for pos, j in enumerate(order):
        after = sum((N[k] for k in order[pos + 1:]), Dec(0))
        lo, hi = max(Dec(0), rest - after), min(N[j], rest)
        v[j] = hi if corner else lo + (hi - lo) * rnd(rng, 0, 1)
        rest -= v[j]
    return v


def check_theorem(models=150, tries=16):
    """Lemma 2, Lemma 3 (exchange) and Theorem 1 on random models."""
    rng = random.Random(20261223)
    done = exchanges = compared = wrong_way = 0
    while done < models:
        digits(60)
        n = rng.choice([2, 3, 3, 4, 5])
        N = [rnd(rng, "0.05", 1) for _ in range(n)]
        D = [[rnd(rng, "0.05", 3) if rng.random() < .75 else Dec(0) for _ in range(n)] for _ in range(n)]
        if any(sum(row) == 0 for row in D):
            continue
        eps = [rnd(rng, "0.05", "0.9")] * n if done % 2 else [rnd(rng, "0.05", "0.9") for _ in range(n)]
        w = [Dec(1)] * n if done % 3 else [rnd(rng, "0.2", 3) for _ in range(n)]
        b = Dec("0.5")
        while b < 3000 and not Quantities(N, D, b, eps, w).holds:
            b *= Dec("1.1")
        Q = Quantities(N, D, b, eps, w)
        if b >= 3000 or b * max(Q.a) > 300:
            continue
        for f in ("1.01", "1.3", "2", "5"):
            need(Quantities(N, D, b * Dec(f), eps, w).holds, "condition (C) is lost when b grows")
        digits(60 + 2 * int(b * max(Q.a) / LN10))
        Q = Quantities(N, D, b, eps, w)
        done += 1
        V = sum(N) * rnd(rng, "0.03", "0.97")
        best = greedy(N, Q.a, V)
        value = lambda S: sum(s * t for s, t in zip(w, S))
        top = value(solve(N, D, best, b, eps))
        last = value(solve(N, D, greedy(N, [-t for t in Q.a], V), b, eps))
        wrong_way += last < top
        for _ in range(tries):
            v = random_allocation(rng, N, V)
            S = solve(N, D, v, b, eps)
            L = [s - t for s, t in zip(Q.e, mul(D, S))]
            need(all(0 < S[j] <= Q.q * N[j] and (1 - Q.q) * Q.e[j] <= L[j] <= Q.e[j] for j in range(n)), "bounds of Lemma 2")
            if max(abs(s - t) for s, t in zip(v, best)) > Dec("1e-20"):
                need(value(S) < top, "an allocation is better than the asymptotic one")
                compared += 1
            i, k = rng.sample(range(n), 2)
            s = min(N[i] - v[i], v[k]) * (1 if rng.random() < .3 else rnd(rng, "0.000001", 1))
            if s <= Dec("1e-12"):
                continue
            u = list(v)
            u[i] += s
            u[k] -= s
            gain = value(solve(N, D, u, b, eps)) - value(S)
            need(gain >= s * (w[i] * Q.g[i] - Q.M[k] * Q.h[k]), "inequality of Lemma 3")
            if Q.a[i] < Q.a[k]:
                need(gain > 0, "an exchange towards the lower index does not help")
            exchanges += 1
    need(wrong_way == models, "planted error (order turned round) not noticed")
    print("Theorem 1: %d random models with 2 to 5 groups, each at the first b on a grid with condition (C): %d other allocations, all worse than "
          "the asymptotic one; %d exchanges satisfy Lemma 3; the opposite order is worse every time" % (models, compared, exchanges))


def check_second_order(models=60):
    """Theorem 5: [W(v) - W(v')] / kappa against Q(v) - Q(v'), in models with ties at the partly filled level."""
    rng = random.Random(594)
    levels = (12, 24, 48)
    worst, half, done = [Dec(0)] * 3, [0, 0], [0, 0]
    for case in range(models):
        digits(50)
        low = case % 2                                  # 0: the tie is at the lowest level, 1: above it
        tie = rng.choice([2, 2, 3])
        e = [Dec(1)] * (tie if not low else rng.choice([1, 2])) + [Dec(2)] * (tie if low else rng.choice([0, 1]))
        n = len(e)
        T = [j for j in range(n) if e[j] == (2 if low else 1)]
        E1 = [j for j in range(n) if e[j] == 1]
        N = [rnd(rng, "0.1", 1) for _ in range(n)]
        D = [[rnd(rng, "0.1", 3) if rng.random() < .85 else Dec(0) for _ in range(n)] for _ in range(n)]
        if any(sum(row) == 0 for row in D):
            D = [[t + 1 for t in row] for row in D]
        digits(330)
        D = [[t * e[j] / s for t in D[j]] for j, s in enumerate(mul(D, N))]
        eps = rnd(rng, "0.1", "0.6")
        room = sum(N[j] for j in T)
        rest = room * rnd(rng, "0.1", "0.9")
        full = [N[j] if low and j in E1 else Dec(0) for j in range(n)]
        pair = []
        for _ in range(2):
            part = random_allocation(rng, [N[j] for j in T], rest)
            v = list(full)
            for j, t in zip(T, part):
                v[j] = t
            pair.append(v)
        v, u = pair
        size = max(abs(s - t) for s, t in zip(v, u))
        if size < Dec("0.001"):
            continue

        def form(x, transposed=True):
            if low:
                return sum(x[i] * N[l] * (D[i][l] + (D[l][i] if transposed else 0)) for i in T for l in E1)
            return sum(x[i] * D[i][k] * x[k] for i in T for k in T)
        target = form(v) - form(u)
        done[low] += 1
        for pos, level in enumerate(levels):
            b = level / eps
            digits(60 + 2 * int(level * max(e) / LN10) + 20)
            y = Dec(-level).exp()
            top = Dec(level) * max(e[j] for j in T)
            kappa = level * y * (Dec(-level) * e[T[0]]).exp() * (1 - (-(1 - eps) * b * e[T[0]]).exp())
            need(top < 200, "level too high")
            ratio = (sum(solve(N, D, v, b, [eps] * n)) - sum(solve(N, D, u, b, [eps] * n))) / kappa
            error = abs(ratio - target) / size
            worst[pos] = max(worst[pos], error)
            if pos == 2 and low:                        # planted error: only D instead of D + D^T
                half[1] += abs(ratio - (form(v, False) - form(u, False))) / size > Dec("0.001")
            if pos == 2 and not low:                    # planted error: twice the form
                half[0] += abs(ratio - 2 * target) / size > Dec("0.001")
    need(worst[2] < Dec("1e-3") and worst[2] < worst[1] < worst[0], "Theorem 5: the error does not go to 0: %s" % worst)
    need(half[0] > done[0] * .8 and half[1] > done[1] * .8, "Theorem 5: planted error not noticed")
    print("Theorem 5: %d models with a tie at the lowest level, %d with a tie above it; largest error of [W(v) - W(v')]/kappa - [Q(v) - Q(v')] "
          "per unit of |v - v'| at eps b e_1 = 12, 24, 48: %s; a wrong form Q is noticed"
          % (done[0], done[1], ", ".join("%.1e" % t for t in worst)))


# Interval arithmetic for two groups of size 1/2, C = [[p, r], [r, p]], so D = 2C, e = p + r and R0 = b e.
DOWN, UP = Context(prec=50, rounding=ROUND_FLOOR), Context(prec=50, rounding=ROUND_CEILING)
HALF, ZERO = Dec("0.5"), Dec(0)


def exp_lo(x):
    return max(ZERO, DOWN.next_minus(DOWN.exp(x)))


def exp_hi(x):
    return UP.next_plus(UP.exp(x))


def right_side(S, v, b, eps, p, r, up):
    """A bound of the right side of the equations at S, from above (up) or from below."""
    near, far = (UP, DOWN) if up else (DOWN, UP)         # near: rounds to the wanted side
    ex = exp_hi if up else exp_lo
    out = []
    for j in (0, 1):
        meet = near.multiply(2, near.add(near.multiply(p, S[j]), near.multiply(r, S[1 - j])))
        L = far.subtract(p + r, meet)                    # a smaller L gives a larger right side
        need(L > 0, "L is not positive")
        load = far.multiply(b, L)
        one = near.multiply(near.subtract(HALF, v[j]), ex(-load))
        two = near.multiply(v[j], ex(-far.multiply(eps, load)))
        out.append(near.add(one, two))
    return out


def enclose(v, R0, eps, p, r):
    """Rigorous bounds for S_1 + S_2 at the positive solution. The right side F is increasing in S. Iterates from 0, rounded down, stay
    below every solution. If F(U) <= U, there is a solution in [0, U]; it is positive (U < 1/2), so it is the only one."""
    b = DOWN.divide(R0, p + r)
    need(b * (p + r) == R0, "b is not exact")
    S = [ZERO, ZERO]
    for _ in range(5000):
        T = right_side(S, v, b, eps, p, r, False)
        if max(abs(T[j] - S[j]) for j in (0, 1)) < Dec("1e-44"):
            break
        S = T
    slope, step = [Dec(1), Dec(1)], Dec("1e-30")         # a direction in which F grows more slowly than the identity
    base = right_side(S, v, b, eps, p, r, True)
    for _ in range(400):
        moved = right_side([S[j] + step * slope[j] for j in (0, 1)], v, b, eps, p, r, True)
        slope = [1 + (moved[j] - base[j]) / step for j in (0, 1)]
    U = [UP.add(S[j], UP.multiply(step, UP.multiply(2, slope[j]))) for j in (0, 1)]
    F = right_side(U, v, b, eps, p, r, True)
    need(all(F[j] <= U[j] < HALF for j in (0, 1)), "no upper bound at R0 = %s" % R0)
    return DOWN.add(S[0], S[1]), UP.add(U[0], U[1])


FIFTH = Dec("0.2")
QUARTER = Dec("0.25")
PAIRS = ((Dec(0), Dec(1)), (Dec(1), Dec(3)))
R0S = (4, 6, 10, 20, 40, 60, 120)


def scientific(lo, hi):
    a, c = "%.4e" % lo, "%.4e" % hi
    need(a == c, "too few digits for the table")
    mantissa, power = a.split("e")
    return mantissa, int(power)


def table_rows():
    """For each R0: survivors of the equal split (the same for both matrices), and of everything to one group."""
    rows = []
    for R0 in R0S:
        row = []
        for p, r in PAIRS:
            one = enclose([HALF, ZERO], Dec(R0), FIFTH, p, r)
            two = enclose([QUARTER, QUARTER], Dec(R0), FIFTH, p, r)
            need(two[0] > one[1], "the equal split is not better at R0 = %d" % R0)
            if R0 <= 40:
                row = row or [scientific(*two)]
                need(row[0] == scientific(*two), "the equal split depends on the matrix")
                row.append(scientific(*one))
        if row:
            rows.append((R0, row))
    return rows


def tex_table(rows):
    cell = lambda t: "%s" % t[0] if t[1] == 0 else "%s\\cdot10^{%d}" % t
    return "\n".join("$%d$ & %s \\\\" % (R0, " & ".join("$%s$" % cell(t) for t in row)) for R0, row in rows)


def split_condition(R0, eps):
    """Condition (E) of Proposition 6 with lambda = 1 (the worst case), rounded to the safe side."""
    q = exp_hi(-DOWN.divide(DOWN.multiply(eps, R0), 2))
    rest = DOWN.subtract(1, q)
    if not DOWN.multiply(eps, R0) >= 2 * LN2 or not UP.multiply(R0, exp_hi(-DOWN.multiply(DOWN.multiply(rest, eps), R0))) < 1:
        return False
    left = DOWN.multiply(eps, exp_lo(-UP.multiply(eps, R0)))
    one = exp_hi(-DOWN.multiply(rest, R0))
    two = UP.multiply(UP.multiply(eps, eps), exp_hi(-DOWN.multiply(DOWN.multiply(2 * eps, rest), R0)))
    three = exp_hi(-DOWN.multiply(DOWN.multiply(1 + eps, rest), R0))
    return left > UP.add(one, UP.multiply(UP.divide(R0, 2), UP.add(two, three)))


def check_pair():
    """Proposition 4 and Proposition 6."""
    getcontext().prec = 50
    rows = table_rows()
    # planted error: groups that meet themselves more often. There the equal split is worse, and the bounds must show it.
    for R0 in (10, 20, 40):
        one = enclose([HALF, ZERO], Dec(R0), FIFTH, Dec(3), Dec(1))
        two = enclose([QUARTER, QUARTER], Dec(R0), FIFTH, Dec(3), Dec(1))
        need(one[0] > two[1], "groups that meet themselves more often: wrong order")
    # Proposition 4: the three conditions at R0 = 36, and the two bounds of the proof at some R0
    b = Dec(36)
    need(FIFTH * b >= 2 * LN2 and b >= 10 and UP.multiply(b, exp_hi(-b / 10)) <= 1 and exp_lo(b * 4 / 5) > 160, "conditions of Proposition 4")
    need(not UP.multiply(Dec(35), exp_hi(Dec(-35) / 10)) <= 1, "planted error (35 for 36) not noticed")
    for R0 in (36, 40, 50):
        x, y, b = Dec(-R0).exp(), (Dec(-R0) / 5).exp(), Dec(R0)
        two = enclose([QUARTER, QUARTER], b, FIFTH, ZERO, Dec(1))[0]
        one = enclose([HALF, ZERO], b, FIFTH, ZERO, Dec(1))[1]
        need(two >= (x + y) / 2 + b * y * y / 20 and one <= (x + y) / 2 + 8 * b * x * y, "bounds of Proposition 4")
    # Proposition 6: condition (E) for eps = 1/5
    first = next(R0 for R0 in range(1, 100) if split_condition(Dec(R0), FIFTH))
    need(first == 18 and all(split_condition(Dec(R0), FIFTH) for R0 in range(18, 300)), "condition (E): the first R0 is %d" % first)
    q = (Dec(-18) / 10).exp()                            # the four numbers at the end of the proof
    left = FIFTH * (Dec(-18) / 5).exp()
    right = (-(1 - q) * 18).exp() + 9 * (FIFTH ** 2 * (-(1 - q) * 36 / 5).exp() + (-(1 - q) * 108 / 5).exp())
    need(q < Dec("0.166") and 18 * (-(1 - q) * 18 / 5).exp() < Dec("0.9") and left > Dec("0.0054") and right < Dec("0.0010"), "numbers at R0 = 18")
    rng, tested = random.Random(6), 0
    digits(120)
    for _ in range(60):
        p, r = rnd(rng, 0, 1), rnd(rng, 1, 3)
        b, V = rnd(rng, 18, 60) / (p + r), rnd(rng, "0.02", "0.98")
        D = [[2 * p, 2 * r], [2 * r, 2 * p]]
        f = lambda t: sum(solve([HALF, HALF], D, [V / 2 + t, V / 2 - t], b, [FIFTH] * 2))
        most = min(V / 2, HALF - V / 2)
        values = [f(most * t / 6) for t in range(7)]
        need(all(s > t for s, t in zip(values, values[1:])), "Proposition 6: the equal split is not the best")
        tested += 1
    print("Proposition 4: equal split against everything to one group, eps = 1/5, for two contact matrices and R0 = %s: interval arithmetic shows "
          "more survivors for the equal split every time; the conditions of the proof hold at R0 = 36; if the groups meet themselves more often, "
          "the order is reversed" % ", ".join(map(str, R0S)))
    print("Proposition 6: for eps = 1/5 the conditions tau < 1 and (E) hold from R0 = 18 on (whole numbers, interval arithmetic); in %d random cases the total gets "
          "worse at each of 6 steps away from the equal split" % tested)
    return rows


def radius(M):
    x = [Dec(1)] * len(M)
    for _ in range(600):
        y = [s + t for s, t in zip(x, mul(M, x))]
        top = max(y)
        x = [t / top for t in y]
    return top - 1


def check_examples():
    digits(60)
    # the authors' example with three groups, contact matrix from p. 9 of their paper
    N, C, eps = [QUARTER, HALF, QUARTER], [[Dec(t) for t in row] for row in ((1, 4, 4), (2, 8, 8), (4, 16, 16))], [FIFTH] * 3
    D = [[C[j][k] / N[k] for k in range(3)] for j in range(3)]
    rho = radius(C)
    need(abs(rho - 25) < Dec("1e-40"), "spectral radius of C")
    need(abs(radius([[N[j] * D[j][k] for k in range(3)] for j in range(3)]) - 25) < Dec("1e-40"), "spectral radius of diag(N) D")
    other = radius(D)
    need(abs(other - 84) < Dec("1e-40"), "spectral radius of D")
    need(mul(D, N) == [9, 18, 36], "exposure indices")
    lo, hi = Dec(30), Dec(80)
    one = [Dec(1)] * 3
    need(Quantities(N, D, hi / 25, eps, one).holds and not Quantities(N, D, lo / 25, eps, one).holds, "condition (C), three groups")
    while hi - lo > Dec("0.001"):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if Quantities(N, D, mid / 25, eps, one).holds else (mid, hi)
    shown = hi.quantize(Dec("0.1"), rounding=ROUND_CEILING)      # rounded up, so that (C) holds at the printed value
    need(Quantities(N, D, shown / 25, eps, one).holds and not Quantities(N, D, (shown - Dec("0.1")) / 25, eps, one).holds, "printed threshold")
    digits(40)
    first, middle, last = [QUARTER, Dec("0.15"), ZERO], [ZERO, Dec("0.4"), ZERO], [ZERO, Dec("0.15"), QUARTER]
    f = lambda v, R0: sum(solve(N, D, v, Dec(R0) / 25, eps))
    need(f(first, "5.8") > f(middle, "5.8") and f(first, "5.7") < f(middle, "5.7") and f(last, 3) > f(first, 3), "switch near R0 = 5.8")
    print("three groups of Gavish and Katriel: spectral radius of C is 25 (of D: 84), indices 9, 18, 36; condition (C) holds from R0 = %.1f on; "
          "(0.25, 0.15, 0) beats (0, 0.4, 0) at R0 = 5.8 and not at 5.7, as in their Figure 1" % shown)
    # three groups with a tie above a lower group
    third = Dec(1) / 3
    N, C = [third] * 3, [[Dec(t) for t in row] for row in ((0, 1, 2), (1, 5, 3), (2, 3, 4))]
    D = C                                                # C / 3 is the contact matrix
    for R0 in (15, 30, 60, 150):
        digits(60 + R0 * 3)
        N = [Dec(1) / 3] * 3
        b, rest = R0 / radius([[t / 3 for t in row] for row in C]), Dec("0.2")
        g = lambda x: sum(solve(N, D, [N[0], x, rest - x], b, eps))
        values = [g(rest * t / 10) for t in range(11)]
        need(all(s > t for s, t in zip(values, values[1:])), "three groups with a tie: group 3 has to come first")
        if R0 == 150:
            y = (-b / 5).exp()
            kappa = b / 5 * y * (-3 * b / 5).exp() * (1 - (-12 * b / 5).exp())
            need(abs((values[0] - values[-1]) / kappa / rest - (Dec(4) - 2) / 3) < Dec("1e-3"), "three groups with a tie: h = 2/3 and 4/3")
    # indices that are almost equal: the threshold cannot be bounded
    digits(80)
    N = [HALF, HALF]
    for R0 in (36, 50, 70):
        s = Dec(10) ** -12
        D = [[ZERO, Dec(2)], [2 + s, ZERO]]
        g = lambda v: sum(solve(N, D, v, Dec(R0), [FIFTH] * 2))
        need(g([QUARTER, QUARTER]) > g([HALF, ZERO]), "indices 1 and 1 + 1e-12")
    need(g([QUARTER, QUARTER]) > g([HALF, ZERO]), "indices 1 and 1 + 1e-12")
    b = Dec(200)
    digits(160)
    g = lambda v: sum(solve(N, D, v, b, [FIFTH] * 2))
    need(g([QUARTER, QUARTER]) < g([HALF, ZERO]), "indices 1 and 1 + 1e-12 at R0 = 200")
    print("ties: with indices 1, 3, 3 group 3 has to come before group 2; with indices 1 and 1 + 1e-12 the equal split still beats the asymptotic "
          "allocation at R0 = 36, 50, 70, and loses at R0 = 200")


def percent_ok(cell, N, C, v, R0):
    """The printed percentage is the exact value, rounded to one digit."""
    digits(40)
    D = [[Dec(C[j][k]) / N[k] for k in range(len(N))] for j in range(len(N))]
    S = solve(N, D, v, Dec(R0) / radius([[Dec(t) for t in row] for row in C]), [FIFTH] * len(N))
    return abs(100 * (sum(N) - sum(S)) - Dec(cell.split()[0])) <= Dec("0.05")


def check_files(rows):
    with open(os.path.join(ROOT, "README.md"), encoding="utf-8") as f:
        readme = f.read()
    with open(os.path.join(ROOT, "paper", "paper.tex"), encoding="utf-8") as f:
        paper = f.read()
    need(tex_table(rows) in paper, "the table of paper/paper.tex differs from the calculated one")
    sys.path.insert(0, ROOT)
    import allocation
    first, second = allocation.tables()
    need(first in readme and second in readme, "a table of README.md differs from the output of allocation.py")
    three = ([QUARTER, HALF, QUARTER], allocation.THREE["C"], [ZERO, Dec("0.15"), QUARTER], [QUARTER, Dec("0.15"), ZERO])
    two = ([HALF, HALF], allocation.PAIR["C"], [HALF, ZERO], [QUARTER, QUARTER])
    cells = 0
    for text, (N, C, one, other) in ((first, three), (second, two)):
        for line in text.split("\n")[2:]:
            R0, left, right = [t.strip() for t in line.strip("|").split("|")]
            need(percent_ok(left, N, C, one, int(R0)) and percent_ok(right, N, C, other, int(R0)), "README.md, line " + line)
            wrong = "%.1f" % (float(left.split()[0]) + .1)
            need(not percent_ok(wrong, N, C, one, int(R0)), "planted error in a table not noticed")
            cells += 2
    print("tables: the table of the paper and the %d numbers of README.md agree with the calculation; a wrong last digit is noticed" % cells)


def main():
    if sys.argv[1:] == ["tables"]:
        getcontext().prec = 50
        print(tex_table(table_rows()))
        return
    check_theorem()
    check_second_order()
    rows = check_pair()
    check_examples()
    check_files(rows)
    print("ALL TESTS PASS")


main()
