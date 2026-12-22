"""Rebuild the table in README.md (gamma = 0.4, two channels) and compare it with the text there.

The partial-observation gap solves equation (2) of Wang, Nazarathy and Taimre by bisection.
The reward is their expression (15), compared with the simplified form in proof.md.
"""
from math import exp, log
from pathlib import Path

G = 0.4


def f(t, c):                      # left side of equation (2)
    E = exp(t/G)
    return E*E*(G*G-c)*(G-2) + 2*E*G*(G-t*(G-1)) - G*(G*G-c)


def reward(t, c):                 # expression (15)
    E = exp(t/G)
    a1 = (E*E*((t-1)*G**3-(3*t-2)*G**2+2*t*G) - 2*E*G*G*(1-G)**2
          + 2*G**4 + (t-3)*G**3 - t*G*G)
    a2 = (G-1)*(E*E*(G-2)+G)
    a3 = G**3 + (t-2)*G*G - t*G - E*E*(G**3-(t+2)*G*G+3*t*G-2*t)
    return (a1-c*a2)/a3


rows = []
for c in (0.02, 0.05, 0.08, 0.12, 0.16, 0.3, 0.4):
    h = min(c, G)
    full = h + (1-h/G)*(1-(1-G)**2)
    if c < 0.16:                  # gamma^2
        lo, hi = 0.0, 12*G        # f > 0 at lo, f < 0 at hi, one root between
        assert f(lo, c) > 0 > f(hi, c)
        for _ in range(100):
            mid = (lo+hi)/2
            lo, hi = (mid, hi) if f(mid, c) > 0 else (lo, mid)
        r = exp(-lo/G)
        part = G + 2*G*(1-G)*r/(2-G+G*r*r)
        assert abs(part-reward(lo, c)) < 1e-12
        # a longer or shorter wait must not do better
        assert all(reward(lo*k/20, c) < part for k in range(1, 60) if k != 20)
        wait = f"{lo:.3f}"
    else:
        part, wait = G, "never switch"
    rows.append(f"| {c:.2f} | {full:.3f} | {part:.3f} | {wait} |")

text = Path(__file__).resolve().parent.parent.joinpath('README.md').read_text()
print("\n".join(rows))
if any(row not in text for row in rows):
    raise SystemExit("FAIL: a row is not in README.md")
print("PASS: example table matches README.md")
