"""Theorem 3: families of floor(N/3) functions with one ratio vector, for a few exponent vectors. A test, not a part of the proof.
The program follows the proof: centres with growing gaps, predicted sizes, then Newton's method for the exact equations at a small eta.
At the end the ratios are computed again from the zeros, and compared by signs in rational arithmetic."""
from fractions import Fraction
import sympy as sp
from mpmath import mp, mpf
from ratios import ratios

mp.dps = 60

# Lemma 5: the two identities as polynomial identities modulo the two critical equations (solved for a and b)
l, y1, y2, c, A, B = sp.symbols("l y1 y2 c A B")
a_, b_ = sp.symbols("a_ b_")
crit = [a_ / y + b_ / (y - l) + c / (y - 1) - A - B * y for y in (y1, y2)]
sol = sp.solve(crit, [a_, b_], dict=True)[0]
n, S, P = sol[a_] + sol[b_] + c, y1 + y2, y1 * y2
assert sp.simplify((1 - y1 / l) * (y2 - l) / (1 - l) * (n + A * (1 - S) + B * (P + S * (1 - S))) - sol[b_]) == 0
assert sp.simplify(y1 / l * y2 * (n + A * (1 + l - S) + B * (P - l + S * (1 + l - S))) - sol[a_]) == 0
print("the two identities for three zeros in a linear field: correct")


def centres(mass, growth):
    "Centres from 0 to 1 whose gaps grow by the given factor, their ratios T, gaps D, and the left kernel nu of DT (signed minors)."
    M, X = len(mass), [mpf(0)]
    for j in range(M - 1):
        X.append(X[-1] + mpf(growth) ** j)
    X = [x / X[-1] for x in X]
    h, cols = mpf(10) ** -20, []
    for k in range(1, M - 1):
        up, down = ([x + (v * h if i == k else 0) for i, x in enumerate(X)] for v in (1, -1))
        cols.append([(p - q) / (2 * h) for p, q in zip(ratios(up, mass), ratios(down, mass))])
    nu = [(-1) ** j * mp.det(mp.matrix([[v[i] for v in cols] for i in range(M - 1) if i != j])) if M > 2 else mpf(1) for j in range(M - 1)]
    big = max(map(abs, nu))
    return X, ratios(X, mass), [q - p for p, q in zip(X, X[1:])], [v / big for v in nu]


def family(m, eta):
    m, eta = [mpf(q) for q in m], mpf(eta)
    N, L = len(m), len(m) // 3
    group = [range(3 * i, 3 * i + 3) for i in range(L)] + [range(k, k + 1) for k in range(3 * L, N)]
    M, mass, growth = len(group), [sum(m[k] for k in g) for g in group], 5
    X, T, D, nu = centres(mass, growth)
    while not all(p * q < 0 for p, q in zip(nu, nu[1:])):                               # Lemma 8: alternating signs if the gaps grow fast enough
        growth *= 2
        assert growth < 1e4
        X, T, D, nu = centres(mass, growth)
    E = [sum(mass[j] / (X[j] - X[i]) for j in range(M) if j != i) for i in range(M)]
    H = [sum(mass[j] / (X[j] - X[i]) ** 2 for j in range(M) if j != i) for i in range(M)]
    assert E[0] > 0 > max(E[1:])

    # the constants of Lemmas 6 and 7 for every group of three, and the two sizes low and high, with kappa (high - low) = const
    lam, s0, K, Lin, kappa, dlam = [], [], [], [], [], []
    for i in range(L):
        a, b, c = (m[k] for k in group[i])
        n, p = a + b + c, c / (a + c)
        P = a * c / (n * (a + c))
        y2 = (1 + mp.sqrt(1 - 4 * P)) / 2
        s, t = (1 - y2) / p, (y2 - p) / (1 - p)
        ds = -s * (1 - t) / (y2 + s * (1 - p) * b / n / (1 - s) ** 2)                   # d s / d lambda
        omega, w = p * y2 / n * (1 + s / (1 - t)), (b * p + c) / n
        lam.append(p), s0.append(s), K.append(omega * E[i] ** 2 + H[i] * P), Lin.append(E[i] * (a + c) / n / ds)
        kappa.append((nu[i - 1] * w * T[i - 1] / D[i - 1] if i else 0) - (nu[i] * (1 - w) * (1 - T[i]) / D[i] if i < M - 1 else 0))
        dlam.append((1 / ds, -E[i] * p * y2 / n / (1 - t)))                              # d lambda / d s and d lambda / d eps
    unit = min(map(abs, kappa))
    low = [unit / abs(k) * (1 if k > 0 else 2) for k in kappa]
    high = [unit / abs(k) * (2 if k > 0 else 1) for k in kappa]
    u = [K[i] * (low[i] + high[i]) / Lin[i] for i in range(L)]                           # s_i = s0_i + eta u_i
    q = [-K[i] * low[i] * high[i] for i in range(L)]                                     # V_i = n_i + eta^2 q_i

    def configuration(z):
        eps, p = [eta * v for v in z[:L]], [lam[i] + eta * z[L + i] for i in range(L)]
        C = [X[0]] + [x + eta * v for x, v in zip(X[1:-1], z[2 * L:])] + [X[-1]]
        r = []
        for i, g in enumerate(group):
            if i < L:
                w = (m[g[1]] * p[i] + m[g[2]]) / mass[i]
                r += [C[i] + eps[i] * (v - w) for v in (0, p[i], 1)]
            else:
                r.append(C[i])
        return r

    def values(z):
        s = ratios(configuration(z), m)
        between = [s[3 * i + 2] for i in range(min(L, M - 1))] + s[3 * L:]
        return ([(s[3 * i] - s0[i]) / eta - u[i] for i in range(L)]
                + [(m[3 * i + 1] / ((1 - s[3 * i]) * s[3 * i + 1]) - mass[i]) / eta ** 2 for i in range(L)]
                + [(p - t) / eta for p, t in zip(between, T)])

    # unknowns: for each function the sizes, shapes and centres; common to all: q_2, ..., q_L and theta
    size = [[high[i] if i == f else low[i] for i in range(L)] for f in range(L)]
    Z = [e + [u[i] * dlam[i][0] + e[i] * dlam[i][1] for i in range(L)] + [mpf(0)] * (M - 2) for e in size]
    norm = sum(v * v for v in nu)
    theta, R, W = sum(k * e for k, e in zip(kappa, size[0])), N - 1, N - 2
    for _ in range(40):
        J, F = mp.matrix(L * R, L * R), mp.matrix(L * R, 1)
        for f in range(L):
            base = values(Z[f])
            goal = [0] * L + q + [theta * v / norm for v in nu]
            for i in range(R):
                F[f * R + i] = base[i] - goal[i]
            for k in range(W):
                step = mpf(10) ** -18
                new = values([v + (step if j == k else 0) for j, v in enumerate(Z[f])])
                for i in range(R):
                    J[f * R + i, f * W + k] = (new[i] - base[i]) / step
            for i in range(1, L):
                J[f * R + L + i, L * W + i - 1] = -1
            for j in range(M - 1):
                J[f * R + 2 * L + j, L * R - 1] = -nu[j] / norm
        if max(map(abs, F)) < mpf(10) ** -30:
            break
        x = mp.lu_solve(J, -F)
        Z = [[v + x[f * W + k] for k, v in enumerate(z)] for f, z in enumerate(Z)]
        q = [q[0]] + [q[i] + x[L * W + i - 1] for i in range(1, L)]
        theta += x[L * R - 1]
    else:
        raise SystemExit("Newton's method did not converge")
    off = max(abs(z[i] / e[i] - 1) for z, e in zip(Z, size) for i in range(L))
    zeros = [configuration(z) for z in Z]
    return [[(x - r[0]) / (r[-1] - r[0]) for x in r] for r in zeros], off


def exact(v):
    s, man, e, _ = mpf(v)._mpf_
    return (-1) ** s * int(man) * Fraction(2) ** e


def signs_agree(r, s, m, tol=Fraction(1, 10 ** 30)):
    "Rational arithmetic: p'/p is positive at the ratio s_k - tol and negative at s_k + tol, for every gap."
    r, s, m = ([exact(v) for v in q] for q in (r, s, map(mpf, m)))
    f = lambda x: sum(q / (x - t) for q, t in zip(m, r))
    return all(f(p + (t - tol) * (q - p)) > 0 > f(p + (t + tol) * (q - p)) for p, q, t in zip(r, r[1:], s))


for m, eta in (([1] * 6, "1e-2"), ([1, 2, 3, 4, 5, 6], "2e-2"), ([1, 1, 1000, 1, 1, 1], "1e-4"), ([1, 10, 100, 1000, 10000, 100000], "1e-6"),
               ([1] * 7, "1e-3"), ([5, 1, 2, 1, 7, 3, 1, 4], "1e-4"), ([1] * 9, "1e-3"), ([1, 2, 3, 4, 5, 6, 7, 8, 9], "1e-4"), ([2, 1, 1, 3, 1, 5, 1, 1, 4, 1, 2], "1e-5")):
    fam, off = family(m, eta)
    common = ratios(fam[0], [mpf(q) for q in m])
    assert len(fam) == len(m) // 3 and all(p < q for r in fam for p, q in zip(r, r[1:]))
    assert all(signs_agree(r, common, m) for r in fam)
    far = min(max(abs(p[k + 1] - p[k] - q[k + 1] + q[k]) / (q[k + 1] - q[k]) for k in range(len(m) - 1)) for i, p in enumerate(fam) for q in fam[:i])
    assert far > 0.1
    print(f"N = {len(m)}, exponents {m}: {len(fam)} functions, ratios equal up to 1e-30, some gap differs by at least {int(100 * far)} percent, "
          f"sizes off the prediction by {mp.nstr(off, 1)}")
    if m == [1, 2, 3, 4, 5, 6]:
        for r in fam:
            print("    zeros ", *[mp.nstr(x, 12) for x in r])
        print("    ratios", *[mp.nstr(x, 12) for x in common])
