"""Theorem 3 (moving slope) on random sums: (1, floor(beta n), rest), beta=5/14+5/(168*2^t)."""
import random, subprocess, sys
from fractions import Fraction as F
SAFE = sys.argv[1]; random.seed(33); ok = bad = 0; ctl = {}
for it in range(int(sys.argv[2])):
    e = random.randint(11, 20); M = random.randint(max(e + 38, 49), 60)
    if M - e < 38: continue
    B = 2**(M - e)
    lo = (55999 * B) // 10000 + 1; hi = (28 * B - 1) // 5
    ts = [t for t in range(e + 1, M) if t % 3 == 2]
    t = M - e if (M - e) % 3 == 2 and len(sys.argv) > 3 else random.choice(ts)
    width = max(2, int(B * 0.46 / 2**t))
    q = (hi - random.randrange(0, width)) | 1
    while q > hi: q -= 2
    if q < lo: continue
    n = q << e; nu = F(n, 2**M)
    beta = F(5, 14) + F(5, 168 * 2**t)
    if not beta * nu > 2: continue
    b = (beta * n).numerator // (beta * n).denominator
    r = subprocess.run([SAFE, '1', str(b), str(n - 1 - b), str(M)], capture_output=True, text=True)
    key = 'M-t==e' if M - t == e else 'ok-range'
    ctl.setdefault(key, [0, 0])[r.returncode != 0] += 1
print('Theorem 3 samples [safe, unsafe] by case:', ctl)
