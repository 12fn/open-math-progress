"""Independent mpmath quadrature of the one-site quantities from their DEFINITIONS in proof.md §2
(g=e^{-ch-h^2/2}(1+ah)^{N-1}, not the code's L-formula / integration-by-parts tricks),
checked for containment in the probe's interval enclosures."""
import subprocess, mpmath as mp
mp.mp.dps = 30
U = 2**48
def run(a, second):
    al = int(mp.floor(a * U)) - 1; ah = al + 3
    r = subprocess.run(["./probe", str(al), str(ah), str(second), "20"], capture_output=True, text=True)
    d = {}
    for line in r.stdout.split("\n"):
        p = line.split()
        if len(p) == 3: d[p[0]] = (float(p[1]), float(p[2]))
    return d, r.returncode
for second, delta in ((0, mp.mpf(-1) / 4), (1, mp.mpf(17) / 20)):
    for a in map(mp.mpf, ["0.146", "0.1", "0.05", "0.03", "0.021", "0.01"]):
        c = (1 - a) / (2 * a); N = c * (1 + 2 * c) + 1 - delta
        h0 = -1 / (2 * a)
        g = lambda h: mp.e ** (-c * h - h * h / 2) * (1 + a * h) ** (N - 1)
        u = lambda h: h / (1 + a * h); t = lambda h: a * u(h)
        p = lambda h: g(h) * mp.e ** (t(h) ** 2 / 2)
        x = lambda h: 1 - a + 2 * a * h; xm = lambda h: 1 + a + 2 * a * h
        q = lambda h: p(h) * mp.e ** (-(1 / (2 * a) + h))
        pts = [h0, -12, -4, 0, 4, 12, 40] if h0 < -12 else [h0, -4, 0, 4, 12, 40]
        Q = lambda f: mp.quad(f, pts)
        z0 = Q(g); mu = Q(lambda h: g(h) * h) / z0
        ell = Q(lambda h: g(h) * (h - mu) * u(h)) / z0
        P0 = Q(p); P1 = Q(lambda h: p(h) * abs(x(h)))
        m0 = Q(lambda h: p(h) * t(h)) / P0 / a**2
        m1 = Q(lambda h: p(h) * abs(x(h)) * t(h)) / P1 / a**2
        Dl = max(Q(q) / P0, Q(lambda h: q(h) * xm(h)) / P1)
        d, rc = run(a, second)
        out = []
        for name, val in (("z0", z0), ("mu", mu), ("ell", ell), ("mass0", P0), ("mass1", P1), ("mean0", m0), ("mean1", m1)):
            lo, hi = d[name]
            out.append(f"{name}={float(val):.6g}{'' if lo <= val <= hi else '!!OUT['+str(lo)+','+str(hi)+']'}")
        out.append(f"Delta={float(Dl):.3g}<=code {d['diff'][1]:.3g} {'ok' if Dl <= d['diff'][1] else '!!'}")
        print(f"half={second} a={float(a)} N={float(N):.1f} rc={rc} " + " ".join(out), flush=True)
