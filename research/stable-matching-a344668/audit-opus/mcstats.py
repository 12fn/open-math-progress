# Summarise Monte Carlo runs against the claimed exact probabilities.
import glob, math
from fractions import Fraction as Fr
claims = {4: Fr(65867261184, 24**8), 5: Fr(301374213542975416320, 120**10)}
for n in (4, 5):
    N = H = 0
    for f in glob.glob(f"mc{n}*.out"):
        a, b, c = map(int, open(f).read().split()); assert a == n; N += b; H += c
    p = H / N; se = math.sqrt(p * (1 - p) / N); q = float(claims[n])
    print(f"n={n} N={N} phat={p:.8f} se={se:.2e} 99.9%CI=[{p-3.29*se:.8f},{p+3.29*se:.8f}] claim={q:.8f} z={(p-q)/se:+.2f}")
