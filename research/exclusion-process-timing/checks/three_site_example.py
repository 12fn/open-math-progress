"""The three-site example from the definition, by a third route (plain floating point, standard library only).
The eight probabilities of the configurations obey the rate equations. We follow them with Runge-Kutta steps over one
period from each of the eight pure starting configurations, together with the expected number of moves over each bond,
and then apply the period map until nothing changes. No matrix exponential, no interval, no test function.
Asserts the currents, the two tables of README.md and the table of gain against period."""
import math
import sys
if not __debug__: raise SystemExit("do not run with -O: it switches the checks off")
if len(sys.argv) > 1 and __name__ == "__main__": raise SystemExit("unknown argument")

A, B = (0.95, 15.0, 0.05, 1.0), (0.05, 15.0, 0.95, 1.0)      # entry, 1->2, 2->3, exit
MEAN = (0.5, 15.0, 0.5, 1.0)

def moves():
    """(from, to, bond) for every allowed move; a configuration is (site 1, site 2, site 3)"""
    out = []
    for s in range(8):
        n = [s >> i & 1 for i in range(3)]
        if not n[0]: out.append((s, s + 1, 0))
        if n[0] and not n[1]: out.append((s, s + 1, 1))      # -1 + 2
        if n[1] and not n[2]: out.append((s, s + 2, 2))      # -2 + 4
        if n[2]: out.append((s, s - 4, 3))
    return out
MOVES = moves()

def rhs(x, r):
    d = [0.0] * 12                                           # 8 probabilities, then 4 counters
    for s, t, k in MOVES:
        f = r[k] * x[s]
        d[s] -= f; d[t] += f; d[8 + k] += f
    return d

def step(x, r, h):
    a = rhs(x, r); b = rhs([u + h / 2 * v for u, v in zip(x, a)], r)
    c = rhs([u + h / 2 * v for u, v in zip(x, b)], r); d = rhs([u + h * v for u, v in zip(x, c)], r)
    return [u + h / 6 * (p + 2 * q + 2 * v + w) for u, p, q, v, w in zip(x, a, b, c, d)]

def follow(x, r, t, n):
    for _ in range(n): x = step(x, r, t / n)
    return x

def periodic(phases, n):
    """law at the start of a period, and moves per period over each bond"""
    cols = []
    for j in range(8):
        x = [0.0] * 12; x[j] = 1.0
        for r, t in phases: x = follow(x, r, t, n)
        cols.append(x)
    p = [1 / 8] * 8
    for rounds in range(1, 20001):
        q = [math.fsum(cols[j][i] * p[j] for j in range(8)) for i in range(8)]
        z = math.fsum(q); q = [u / z for u in q]
        change = math.fsum(abs(u - v) for u, v in zip(p, q)); p = q
        if change < 1e-15: break
    assert change < 1e-15, "the law did not settle"
    return p, [math.fsum(cols[j][8 + k] * p[j] for j in range(8)) for k in range(4)]

def current(phases, n):
    p, c = periodic(phases, n); T = sum(t for _, t in phases)
    assert max(c) - min(c) < 1e-11, "the four bonds must carry the same current"
    return c[0] / T

def occupation(x): return [math.fsum(x[s] for s in range(8) if s >> i & 1) for i in range(3)]

def curve(points=80, n=2000):
    """(time, occupations) at equally spaced times over one period, and moves per bond in each phase"""
    p, _ = periodic(((A, .2), (B, .2)), n); x = p + [0.0] * 4; out = [(0.0, occupation(x))]; counts = []
    for m, r in enumerate((A, B)):
        x[8:] = [0.0] * 4
        for i in range(points // 2):
            x = follow(x, r, .4 / points, 2 * n // points); out.append((m * .2 + (i + 1) * .4 / points, occupation(x)))
        counts.append(x[8:])
    return out, counts

def main():
    exact = 645 / 2278
    jav = current(((MEAN, .4),), 2000); jper = current(((A, .2), (B, .2)), 2000)
    print("constant rates  J_av  = %.12f   645/2278 = %.12f" % (jav, exact)); assert abs(jav - exact) < 1e-11, "J_av"
    print("periodic rates  J_per = %.12f" % jper); assert abs(jper - 0.28325625383722862) < 1e-11, "J_per"
    gain = 100 * (jper / jav - 1); print("gain %.5f %%" % gain); assert "%.5f" % gain == "0.03996", "gain"
    pts, counts = curve(); n = 0
    want = {0.0: "0.4062 0.7404 0.3082", .1: "0.4331 0.7659 0.2815", .2: "0.4620 0.7866 0.2575",
            .3: "0.4361 0.7601 0.2855", .4: "0.4062 0.7404 0.3082"}
    for t, o in pts:
        for w in want:
            if abs(t - w) < 1e-9:
                got = " ".join("%.4f" % u for u in o); print("time %.1f  occupations %s" % (t, got)); n += 1
                assert got == want[w], "table of occupations"
    assert n == 5
    p, _ = periodic(((MEAN, .4),), 500); got = " ".join("%.4f" % u for u in occupation(p))
    print("constant    occupations", got); assert got == "0.4337 0.7638 0.2831", "table of occupations"
    for name, c, w in zip(("phase 1", "phase 2"), counts, ("0.10766 0.05181 0.00565 0.05639", "0.00565 0.06149 0.10765 0.05692")):
        got = " ".join("%.5f" % u for u in c); print(name, "moves per bond", got); assert got == w, "table of moves"
    print("total   moves per bond", " ".join("%.6f" % (u + v) for u, v in zip(*counts)), "  constant %.6f" % (.4 * exact))
    m = 0
    for T, w in ((.1, "+0.0093"), (.4, "+0.0400"), (1, "-0.2921"), (2, "-1.8155"), (4, "-7.2606"), (10, "-28.0632")):
        g = "%+.4f" % (100 * (current(((A, T / 2), (B, T / 2)), max(500, int(T * 1250))) / exact - 1)); m += 1
        print("period %4.1f  gain %s %%" % (T, g)); assert g == w, "gain against period"
    assert m == 6
    print("CHECK PASSED")
if __name__ == "__main__": main()
