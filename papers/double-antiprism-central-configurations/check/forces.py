"""A count from Newton's law on all 3n bodies in space. Floating point: evidence, not a proof. Needs NumPy.
It uses nothing of the proof: not the functions F, G, not the curve h, not the bound 6/5.
The unknowns are the radius a of the middle ring and the height b. The outer rings have the radius 1 and the masses 1,
the middle ring has the mass m for each body. The force is 1/r^p (gravity: p = 2)."""
import numpy as np


def bodies(n, a, b, m):
    t = 2 * np.pi * np.arange(n) / n
    f = t + np.pi / n
    x = np.concatenate([a * np.cos(t), np.cos(f), np.cos(f)])
    y = np.concatenate([a * np.sin(t), np.sin(f), np.sin(f)])
    z = np.concatenate([np.zeros(n), np.full(n, b), np.full(n, -b)])
    return np.stack([x, y, z], 1), np.concatenate([np.full(n, m), np.ones(2 * n)])


def residual(n, a, b, m, p):
    "a, b are arrays. Pull towards the centre divided by the distance: (upper body, horizontal) - (vertical), (middle body) - (vertical)"
    c, s = np.cos(np.pi / n), np.sin(np.pi / n)
    mid = hor = ver = 0.0
    for j in range(n):
        ct, st = np.cos(2 * np.pi * j / n), np.sin(2 * np.pi * j / n)
        cf, sf = np.cos((2 * j + 1) * np.pi / n), np.sin((2 * j + 1) * np.pi / n)
        if j:
            mid = mid + m * a * (1 - ct) * (a * a * ((1 - ct) ** 2 + st * st)) ** (-(p + 1) / 2)
            dx, dy = c - cf, s - sf
            hor = hor + (dx * c + dy * s) * (dx * dx + dy * dy) ** (-(p + 1) / 2)
        mid = mid + 2 * (a - cf) * ((a - cf) ** 2 + sf * sf + b * b) ** (-(p + 1) / 2)
        dx, dy = c - a * ct, s - a * st
        w = m * (dx * dx + dy * dy + b * b) ** (-(p + 1) / 2)
        hor, ver = hor + (dx * c + dy * s) * w, ver + w
        dx, dy = c - cf, s - sf
        w = (dx * dx + dy * dy + 4 * b * b) ** (-(p + 1) / 2)
        hor, ver = hor + (dx * c + dy * s) * w, ver + 2 * w
    return (hor - ver) / n, (mid / a - ver) / n


def newton(n, x, m, p):
    for _ in range(60):
        h = 1e-6
        pts = np.exp(np.array([x, x + [h, 0], x - [h, 0], x + [0, h], x - [0, h]]))
        r = np.array(residual(n, pts[:, 0], pts[:, 1], m, p))
        J = np.stack([(r[:, 1] - r[:, 2]) / (2 * h), (r[:, 3] - r[:, 4]) / (2 * h)], 1)
        if abs(np.linalg.det(J)) < 1e-300:
            return None
        step = np.linalg.solve(J, r[:, 0])
        x = x - np.clip(step, -0.05, 0.05)
        if np.max(np.abs(step)) < 1e-10:
            return np.exp(x)
    return None


def central(n, a, b, m, p):
    "largest deviation of (pull on a body) from (-lambda times its position), over all 3n bodies and all three coordinates"
    q, mass = bodies(n, a, b, m)
    pull = np.empty_like(q)
    for i in range(3 * n):
        d = q - q[i]
        r2 = (d * d).sum(1)
        r2[i] = 1
        pull[i] = (d * (mass * r2 ** (-(p + 1) / 2))[:, None]).sum(0)
    la = -(pull * q).sum() / (q * q).sum()
    return la, np.max(np.abs(pull + la * q)) / (abs(la) * (1 + a))


def solutions(n, m=1.0, p=2.0, lo=0.02, hi=50.0, size=500):
    "all solutions found in the square [lo, hi]^2: cells with sign changes of both functions (or next to one), then Newton"
    t = np.linspace(np.log(lo), np.log(hi), size) + 1e-5
    A, B = np.meshgrid(np.exp(t), np.exp(t), indexing="ij")
    marks = []
    for f in residual(n, A, B, m, p):
        s = f > 0
        k = s[:-1, :-1].astype(int) + s[1:, :-1] + s[:-1, 1:] + s[1:, 1:]
        u = (k > 0) & (k < 4)
        for axis in (0, 1):
            v = np.moveaxis(u, axis, 0).copy()
            v[1:], v[:-1] = v[1:] | np.moveaxis(u, axis, 0)[:-1], v[:-1] | np.moveaxis(u, axis, 0)[1:]
            u = np.moveaxis(v, 0, axis)
        marks.append(u)
    found = []
    for i, j in np.argwhere(marks[0] & marks[1]):
        x = newton(n, np.array([(t[i] + t[i + 1]) / 2, (t[j] + t[j + 1]) / 2]), m, p)
        if x is None or not (lo < x[0] < hi and lo < x[1] < hi):
            continue
        if all(np.max(np.abs(np.log(x) - np.log(y))) > 1e-6 for y in found):
            found.append(x)
    for a, b in found:
        la, dev = central(n, a, b, m, p)
        if not (la > 0 and dev < 1e-9):
            raise SystemExit(f"FAILED: not central: {n} {m} {p} {a} {b} {dev}")
    return sorted(map(tuple, found))


def show(s):
    return "  ".join(f"({a:.4f}, {b:.4f})" for a, b in s)


def expect(n, count, **k):
    s = solutions(n, **k)
    if len(s) != count:
        raise SystemExit(f"FAILED: n = {n} {k}: {count} expected, found {show(s)}")
    return s


def main():
    print("equal masses, gravity, 0.02 <= radius, height <= 50: the solutions (radius of the middle ring, height)")
    for n in (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 20, 30, 50):
        print(f"  n = {n}: 1 solution ", show(expect(n, 1)))
    zoom = dict(lo=0.05, hi=5.0, size=700)
    print("other middle masses m, gravity, 0.05 <= radius, height <= 5")
    for m, n in ((0.001, 3), (0.01, 4), (0.1, 5), (0.3, 8), (0.45, 12), (0.5, 13), (0.5, 14), (0.5, 15), (0.52, 14), (0.52, 15)):
        print(f"  m = {m}, n = {n}: 3 solutions", show(expect(n, 3, m=m, **zoom)))
    for m in (0.5, 0.54, 0.6, 0.75, 0.9, 2.0, 100.0):
        ns = (12, 16) if m == 0.5 else (3, 5, 9, 14, 15, 16, 18, 23)
        for n in ns:
            expect(n, 1, m=m, **zoom)
        print(f"  m = {m}: 1 solution for n =", *ns)
    print("other forces 1/r^p, m = 1, n = 4, 0.2 <= radius, height <= 5")
    for p, k in ((1.05, 1), (3.0, 1), (6.0, 1), (6.96, 1), (6.98, 3), (7.0, 3), (9.0, 3)):
        print(f"  p = {p}: {k} solution{'s' if k > 1 else ' '}", show(expect(4, k, p=p, lo=0.2, hi=5.0, size=1400)))
    print("FORCES: ALL CASES AS STATED")


if __name__ == "__main__":
    main()
