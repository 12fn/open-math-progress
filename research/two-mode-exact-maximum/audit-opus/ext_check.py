"""Numerical checks of the hand estimates in extension-three-rows.md (not part of the proof)."""
import math
import random
import numpy as np
from ext_m3 import hp, mats, K


def scores(n, J):   # same formula as ext_m3.scores; no tolerance assertion, differences here are >> 1e-6
    w, V = np.linalg.eigh(J)
    x = np.abs(V[:, :, 2])
    d = np.einsum('kii->ki', J)
    return (n + 3) * x[:, 0] - (x * (1 + d / np.sqrt(w[:, 2])[:, None])).sum(1)

rng = random.Random(3)


def pieces(n, J):
    w, V = np.linalg.eigh(J)
    x = np.abs(V[:, 2])
    t = x / x[0]
    return w[2], t


# Step 1: moving a second {1,2} column to {1}
bad = tot = 0
for _ in range(200000):
    d0, w = rng.randrange(2, 200), rng.randrange(2, 12)
    d1, d2 = rng.randrange(w + 1, 200), rng.randrange(w, 200)
    n = d0 + d1 + d2 - 1 - w
    A = mats(*[np.array([v]) for v in (d0, d1, d2, 1, 0, w)])
    mu, t = pieces(n, A[0])
    if t[1] ** 2 + t[2] ** 2 > .4 or n < 27:
        continue
    B = mats(*[np.array([v]) for v in (d0, d1, d2 - 1, 1, 0, w - 1)])
    a, b = scores(n, A)[0], scores(n, B)[0]
    if a <= 0:
        continue
    tot += 1
    bad += b <= a
print('step 1: tested', tot, 'violations', bad)

# Step 2: explicit path, n > 1200
worst = -9
for n in list(range(1200, 6000)) + [rng.randrange(6000, 10 ** 6) for _ in range(3000)]:
    R = math.sqrt(n / 3)
    s2 = math.ceil(1.3 * math.sqrt(R))
    s1 = math.ceil(3.3 * R)
    while (n + 2 + s1 + s2) % 3:
        s1 += 1
    d0 = (n + 2 + s1 + s2) // 3
    assert d0 - s1 >= 2 and d0 - s2 >= 1
    D = float(hp(n, (d0, d0 - s1, d0 - s2)))
    worst = max(worst, n + 2 - D - R)
print('step 2: largest loss-R of the explicit path', worst)

# Step 3: G(w) at R=10 and the lower bound on random graphs meeting T<=tau
y = np.linspace(.01, 5, 500000)
G = lambda w: (w / (6.36 * y) + 1.1 * y + 1.44 * y * y - .11 * w).min()
print('step 3: G(2), G(8) =', G(2), G(8))
low = slack = 9
bad = tot = 0
while tot < 100000:
    n = rng.randrange(300, 5000)
    R = math.sqrt(n / 3)
    cap = int((R + K) ** 2)
    b01, b02, b12, b3 = rng.randrange(5), rng.randrange(5), rng.randrange(5), rng.randrange(3)
    w1, w2, w12 = b01 + b3, b02 + b3, b12 + b3
    if w1 + w2 < 2 or (w1 > 0) + (w2 > 0) + (w12 > 0) < 2:
        continue
    E = b01 + b02 + b12 + 2 * b3
    d1, d2 = (cap - int(rng.random() ** 2 * 8 * R) for _ in range(2))
    d0 = n + E - d1 - d2
    if min(d1 - b01 - b12 - b3, d2 - b02 - b12 - b3, d0 - b01 - b02 - b3) < 0:
        continue
    A = mats(*[np.array([v]) for v in (d0, d1, d2, w1, w2, w12)])
    mu, t = pieces(n, A[0])
    Dm = n + 2 - R - K
    tau = 2 * K / Dm + (K / Dm) ** 2
    if t[1] ** 2 + t[2] ** 2 > tau or mu > (R + K) ** 2:
        continue
    tot += 1
    loss = n + 2 - scores(n, A)[0]
    lb = R - 1.1 * (w1 + w2) / R + sum((w / (6.36 * R * s) + s * (1 + R)) for w, s in ((w1, t[1]), (w2, t[2]))) \
        + 1.44 * R * R * (t[1] ** 2 + t[2] ** 2)
    # the estimate needs only T<=tau, mu<=(R+K)^2 and D(1-T/4)/2 >= 1.44 R^2, tested here
    T = t[1] ** 2 + t[2] ** 2
    if (n + 2 - loss) * (1 - T / 4) / 2 >= 1.44 * R * R:
        bad += 1
        slack = min(slack, loss - lb)
    low = min(low, loss - R)
print('step 3: graphs', tot, 'meeting the hypotheses of the estimate:', bad, 'least (loss - lower bound)', slack, 'smallest loss-R', low)
