"""Independent look at the symmetric periodic orbit, in the original variables x, y, z.  Floating point, NOT a proof.
Usage: python3 shoot.py          Needs numpy and scipy.  Shares no code with check_orbit.py.

The orbit is found from a plain simulation at r = 400, where it attracts, and followed down in r by shooting:
start at x = 0 with (y, z) = (y0, z0) and ask for (0, -y0, z0) half a period later.
ratio = (time average of x^2 z on the orbit) / (beta (r-1)^2), the value at the steady states.
The average is also computed from the averages of z and z^2 (Goluskin's identity (I)).
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
S, B = 10.0, 8 / 3

def rhs(t, u, r):
    x, y, z = u[:3]
    return [S * (y - x), r * x - y - x * z, x * y - B * z, x * x * z, z, z * z][:len(u)]

def run(y0, z0, T, r, n=6):
    s = solve_ivp(rhs, [0, T], [0, y0, z0, 0, 0, 0][:n], args=(r,), method="DOP853", rtol=3e-14, atol=1e-13 * r)
    return s.y[:, -1]

def orbit(g, r):
    g = np.array(g, float)
    def gap(g):
        u = run(*g, r, 3); return np.array([u[0], u[1] + g[0], u[2] - g[1]])
    for _ in range(12):
        f = gap(g); J = np.zeros((3, 3))
        for j in range(3):
            h = 1e-6 * abs(g[j]); d = np.zeros(3); d[j] = h; J[:, j] = (gap(g + d) - gap(g - d)) / (2 * h)
        step = np.linalg.solve(J, -f); g = g + step
        if np.max(np.abs(step / g)) < 1e-12: break
    assert np.max(np.abs(step / g)) < 1e-9, "no convergence"
    return g

def ratios(g, r):
    u = run(*g, r); m = u[3:] / g[2]
    return m[0] / (B * (r - 1) ** 2), (11 * (r - 1) * m[1] - 10 * m[2]) / (r - 1) ** 2, m[0]

def simulate(r, T):
    s = solve_ivp(rhs, [0, 50], [1.0, 2.0, 20.0], args=(r,), rtol=1e-10, atol=1e-10)
    s = solve_ivp(rhs, [0, T], list(s.y[:, -1]) + [0, 0, 0], args=(r,), rtol=1e-9, atol=1e-9)
    return s.y[3:, -1] / T

r = 400.0
s = solve_ivp(rhs, [0, 60], [1.0, 2.0, 300.0], args=(r,), rtol=1e-11, atol=1e-9)
cross = lambda t, u, r: u[0]
s = solve_ivp(rhs, [0, 3], s.y[:, -1], args=(r,), method="DOP853", rtol=1e-12, atol=1e-10, events=cross)
i = next(k for k in range(1, len(s.t_events[0])) if s.y_events[0][k][1] > 0)
g = orbit([s.y_events[0][i][1], s.y_events[0][i][2], s.t_events[0][i + 1] - s.t_events[0][i]], r)
R0 = 1028682470881 / 28682470881
print("      r        beta(r-1)^2     orbit mean      ratio          ratio from (I)")
known = {}
for t in (400, 300, 200, 150, 120, 100, 80, 65, 55, 47, 40, 36, R0, 35.8, 35, 32, 28):
    # small steps so that Newton's method stays on the same family
    while r > t:
        r = max(t, r - max(0.5, r / 25)); g = orbit(g, r)
    a, b, m = ratios(g, r); known[t] = g; ok = abs(a - b) < 1e-10
    if t in (400, 100, 40, 36, R0, 35.8, 35, 32, 28): print("%10.6f %14.4f %14.4f  %.10f   %.10f" % (r, B * (r - 1) ** 2, m, a, b))
    if not ok: sys.exit("the two ways to compute the mean disagree")
f = lambda r: ratios(orbit(known[R0], r), r)[0] - 1
print("ratio - 1 at r = %.8f: %.3e" % (R0, f(R0)))
print("ratio = 1 near r = %.6f" % brentq(f, 35.8, 35.9, xtol=1e-9))
if f(R0) <= 0: sys.exit("no violation at the proved threshold")
m = simulate(28.0, 2000.0)
print("ordinary chaotic run at r = 28, time 2000: mean of x^2 z about %.0f, against 1944" % m[0])
print("shoot.py: finished")
