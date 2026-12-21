"""Own exact DP for online value V and realized top-k prophet P.
Offers: list of (w, p) in chronological order."""
from fractions import Fraction as Fr
from itertools import product, permutations


def online(offers, k):
    """Backward Bellman on V_r, r=0..k. Works for floats or Fractions."""
    zero = offers[0][0] * 0 if offers else 0
    V = [zero] * (k + 1)
    for w, p in reversed(offers):
        V = [V[0]] + [(1 - p) * V[r] + p * max(V[r], w + V[r - 1]) for r in range(1, k + 1)]
    return V[k]


def prophet_enum(offers, k):
    """Exact enumeration over 2^n outcomes."""
    n = len(offers)
    tot = offers[0][0] * 0
    for bits in product((0, 1), repeat=n):
        pr = 1
        vals = []
        for b, (w, p) in zip(bits, offers):
            pr = pr * (p if b else (1 - p))
            if b:
                vals.append(w)
        if pr == 0:
            continue
        vals.sort(reverse=True)
        tot += pr * sum(vals[:k])
    return tot


def prophet_layer(offers, k):
    """Layer cake: P = sum over price levels (w_l - w_{l+1}) E min(k, #succ with price >= w_l).
    Independent of the formula; O(n k)."""
    srt = sorted(offers, key=lambda o: o[0], reverse=True)
    one = srt[0][1] ** 0
    zero = one - one
    dist = [one] + [zero] * k  # capped count of successes among processed (higher) offers
    P = zero
    i = 0
    n = len(srt)
    while i < n:
        w = srt[i][0]
        while i < n and srt[i][0] == w:
            p = srt[i][1]
            nd = [zero] * (k + 1)
            for c, q in enumerate(dist):
                if q == 0:
                    continue
                nd[c] += q * (1 - p)
                nd[min(k, c + 1)] += q * p
            dist = nd
            i += 1
        nxt = srt[i][0] if i < n else zero
        P += (w - nxt) * sum(c * q for c, q in enumerate(dist))
    return P


def worst_order_ratio(offers, k):
    P = prophet_layer(offers, k)
    best = None
    for perm in permutations(offers):
        v = online(list(perm), k)
        if best is None or v < best:
            best = v
    return best / P, best, P
