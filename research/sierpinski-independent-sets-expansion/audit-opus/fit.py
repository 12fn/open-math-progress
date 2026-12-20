# Fit N^3(z - F_N) from the (4) bracket; check (5) and the stage-one split numerically.
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
getcontext().prec = 45
rows = []
for line in open('largeN.out'):
    p = line.split(); rows.append((int(p[0]), D(p[1]), D(p[2])))

def lsq(pts, deg):
    # normal equations in Decimal
    n = deg + 1
    A = [[D(0)] * n for _ in range(n)]; b = [D(0)] * n
    for x, y in pts:
        pw = [x ** j for j in range(n)]
        for i in range(n):
            b[i] += pw[i] * y
            for j in range(n): A[i][j] += pw[i] * pw[j]
    for i in range(n):
        for k in range(i + 1, n):
            f = A[k][i] / A[i][i]
            for j in range(n): A[k][j] -= f * A[i][j]
            b[k] -= f * b[i]
    c = [D(0)] * n
    for i in reversed(range(n)):
        c[i] = (b[i] - sum(A[i][j] * c[j] for j in range(i + 1, n))) / A[i][i]
    return c

print("target c0 = 17/48 =", float(Fr(17, 48)), " c1 = -803/960 =", float(Fr(-803, 960)))
for lo_N in (30, 60, 100):
    for deg in (2, 3, 4):
        for name, idx in (("lower", 1), ("upper", 2), ("mid", None)):
            pts = []
            for N, lo, hi in rows:
                if N < lo_N: continue
                y = (lo + hi) / 2 if idx is None else (lo if idx == 1 else hi)
                pts.append((D(N).sqrt() ** -1, y))
            c = lsq(pts, deg)
            print(f"N>={lo_N} deg={deg} {name:5s} c0={float(c[0]):.6f} c1={float(c[1]):.5f} c2={float(c[2]):.4f}")
# constrained: fix c0=17/48, c1=-803/960, look at N*(remainder)
print("N*(mid - 17/48 + 803/(960 sqrt N)) :")
for N, lo, hi in rows:
    if N in (50, 100, 200, 300, 400, 600, 1000, 2000, 4096):
        m = (lo + hi) / 2; r = m - D(17) / 48 + D(803) / 960 / D(N).sqrt()
        print(N, f"{float(N*r):.4f}  halfwidth*N={float(N*(hi-lo)/2):.4f}")

# (5) check
def Ilist(n):
    I = [1, 1]
    for m in range(2, n + 1): I.append(I[-1] + (m - 1) * I[-2])
    return I
IL = Ilist(20000)
a, b, c = D(7) / 24, D(-7) / 48, D(37) / 1920
print("check (5): (log I_m - main - a u - b u^2 - c u^3)/u^4")
for m in (100, 1000, 5000, 20000):
    M = D(m); u = 1 / M.sqrt()
    main = M / 2 * (M.ln() - 1) + M.sqrt() - D('0.25') - D(2).ln() / 2
    r = D(IL[m]).ln() - main - a * u - b * u * u - c * u ** 3
    print(m, f"{float(r / u**4):.5f}")
print("check A3 -> c:", Fr(-7933, 414720) - Fr(7, 24) * Fr(-119, 1152) + Fr(7, 24) ** 3 / 3)
# stage-one split B_N
def F(N):
    N = D(N); s = N.sqrt()
    return (N.ln() - 1) / N + 2 / (N * s) + (D('0.5') - D(2).ln()) / N ** 2 - D(5) / (12 * N * N * s) + D(17) / (48 * N ** 3)
print("N^3(B_N - F_N), target -7/48 =", -7 / 48)
for N in (100, 1000, 4096, 20000):
    r0 = D(IL[N - 1]) / D(IL[N])
    B = 2 * D(IL[N]).ln() / N ** 2 + (1 + r0 * r0).ln() / N
    print(N, f"{float(D(N)**3 * (B - F(N))):.5f}")
