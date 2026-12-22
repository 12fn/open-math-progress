"""Search for an improving first bet, in floating point. An illustration, not a proof.

Bold's success probability B only jumps upwards. So if some bet beats bold, a
bet whose two outcomes sit exactly on jumps of B beats it too. We try all pairs
among the largest jumps of B, for random games. "ordinary" is the game where the
goal grows before success is checked. "extra" covers the additional starting
fortunes (1 <= F < 1+a, scaled) when success is checked first.

Usage: one_step.py [games] [jumps] [seed]
"""
import heapq
import random
import sys

games, jumps, seed = [int(x) for x in (sys.argv[1:] + ["150", "160", "1"][len(sys.argv)-1:])]
random.seed(seed)
NUDGE = 1e-12  # move parents up by this factor, so rounding cannot fake a jump
FLAG = 1e-10


def bold(x, r, b, w):
    """Success probability of bold play, by following its one undecided branch."""
    total, weight = 0.0, 1.0
    while weight > 1e-16 and x > 0:
        if x >= 1:
            return total + weight
        if x < b:
            x, weight = x/b, weight*w
        else:
            total += weight*w
            x, weight = (x-b)/(r*b), weight*(1-w)
    return total


def jump_points(r, b, w, count):
    """(fortune, B there, jump size), largest jumps first."""
    heap, found = [(-1.0, 1.0, 1.0)], []
    while heap and len(found) < count:
        size, x, h = heapq.heappop(heap)
        found.append((x, h))
        heapq.heappush(heap, (size*w, b*x, w*h))
        if b + r*b*x < 1:
            heapq.heappush(heap, (size*(1-w), b+r*b*x, w+(1-w)*h))
    return found + [(0.0, 0.0)]


def margin(r, a, w):
    return (1-w)**2*bold((1-r)/r**2, r, (1+a)/(1+r), w) - w*(2*w-1)


def switch(r, a):
    lo, hi = 0.5, 1/(1+r)
    for _ in range(60):
        mid = (lo+hi)/2
        lo, hi = (mid, hi) if margin(r, a, mid) >= 0 else (lo, mid)
    return lo


def worst(r, a, w):
    b, q = (1+a)/(1+r), 1-w
    points = sorted(jump_points(r, b, w, jumps))
    top = {"ordinary": -1.0, "extra": -1.0}
    for i, (x, hx) in enumerate(points):
        for y, hy in points[:i+1]:
            F = b*(x+r*y)*(1+NUDGE)
            if x >= 1 or F >= 1+a:
                continue
            kind = "ordinary" if F < 1 else "extra"
            value = bold(F, r, b, w) if F < 1 else w+q*bold((F-b)/(r*b), r, b, w)
            top[kind] = max(top[kind], w*hx+q*hy-value)
    return top


def constructed(r, a, w):
    """Excess of the bet built in Theorem 6, and the excess the proof predicts."""
    b, q = (1+a)/(1+r), 1-w
    t, m = (1-b)/(r*b), 0
    while b**m >= t:
        m += 1
    u, v = b**(m+1), b**(2*m+2)
    x, y = (b+r*b*u)*(1+NUDGE), b*v*(1+NUDGE)
    got = w*bold(x, r, b, w)+q*bold(y, r, b, w)-bold(b*(x+r*y), r, b, w)
    return got, w**(2*m+1)*q*(-margin(r, a, w))


tested = {"b<r": 0, "b>=r": 0}
top = {"ordinary": -1.0, "extra": -1.0}
while sum(tested.values()) < games:
    r = random.uniform(0.15, 0.98)
    edge = r+r*r-1
    kind = random.choice(["below", "switch", "above", "just above"])
    if kind in ("below", "switch"):
        if edge < 0.03:
            continue
        a = random.uniform(0.02, edge-0.005)
        w = switch(r, a)
        w = 0.5+(w-0.5)*(random.random() if kind == "below" else 1-10**random.uniform(-7, -2))
        if margin(r, a, w) < 0:
            continue
    else:
        lo = max(0.02, edge)
        a = random.uniform(lo, r) if kind == "above" else lo+(r-lo)*10**random.uniform(-6, -1)
        w = random.choice([1/(1+r), random.uniform(0.5, 1/(1+r))])
    now = worst(r, a, w)
    for k in top:
        assert now[k] < FLAG, (k, r, a, w, now[k])
        top[k] = max(top[k], now[k])
    tested["b<r" if kind in ("below", "switch") else "b>=r"] += 1
print(f"No improving bet in {games} games that pass the test {tested}. Largest excess:",
      ", ".join(f"{k} {v:.1e}" for k, v in top.items()))

found = 0
trials = max(20, games//5)
for _ in range(trials):
    r = random.uniform(0.72, 0.95)
    a = random.uniform(0.03, r+r*r-1.02)
    c, p = switch(r, a), 1/(1+r)
    w = c+(p-c)*random.uniform(0.05, 1)
    assert margin(r, a, w) < 0
    got, predicted = constructed(r, a, w)
    assert predicted > 0 and abs(got-predicted) < 1e-10, (r, a, w, got, predicted)
    found += worst(r, a, w)["ordinary"] > FLAG
print(f"In {trials} games that fail the test the bet built in the proof has the predicted gain.",
      f"The search alone finds one in {found}.")
