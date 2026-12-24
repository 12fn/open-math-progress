"""Simulated paths for the figure. An illustration of how computations mislead here, not evidence for anything.

The law: X = Y - 1 with P(Y = 2^k) = w_k / 2^k, w_k = 1/(1+log2 k) - 1/(1+log2(k+1)), k >= 1, and Y = 0 otherwise.
The w_k add up to 1, so E Y = 1 and E X = 0. (The program stops at k = 60. The larger jumps
have probability below 2^-60, so no simulation will ever show one. But they carry 1/(1+log2 61) = 14 percent of the mean.)
Between two jumps the walk goes down by 1 in each step. So the program draws the waiting times and the jumps only, and adds
up S_n^+ / n^(3/2) between them with prefix sums."""
import array, bisect, itertools, math, random

SEED, PATHS, LOG = 1059, 40, 21          # 40 paths with 2^21 steps
PER = 4                                  # points of the curves in each octave

def weights(K=60):
    l = lambda k: 1 + math.log2(k)
    return [1 / l(k) - 1 / l(k + 1) for k in range(1, K + 1)]

def points(log):
    return sorted({round(2 ** (i / PER)) for i in range(log * PER + 1)})

def step_by_step(paths, log, seed=SEED):
    """The same as simulate, one step at a time. Slow; used as a test of simulate for short paths."""
    rng, N, W, out = random.Random(seed), 2 ** log, weights(), []
    cum = list(itertools.accumulate(w / 2 ** k for k, w in enumerate(W, 1)))
    lq, want = math.log(1 - cum[-1]), set(points(log))
    for _ in range(paths):
        S, total, curve, wait = 0, 0.0, [], int(math.log(1.0 - rng.random()) / lq)
        for n in range(1, N + 1):
            if wait:
                wait -= 1; S -= 1
            else:
                S += 2 ** (min(bisect.bisect_right(cum, rng.random() * cum[-1]), len(cum) - 1) + 1) - 1
                wait = int(math.log(1.0 - rng.random()) / lq) if n < N else 0
            total += max(S, 0) * n ** -1.5
            if n in want: curve.append(total)
        out.append(curve)
    return out

def simulate(PATHS=PATHS, LOG=LOG, seed=SEED):
    """For each path the partial sums of S_n^+ / n^(3/2) at points(LOG), and the share of n in (N/2, N] with S_n > 0."""
    rng, N, POINTS = random.Random(seed), 2 ** LOG, points(LOG)
    h1 = array.array('d', itertools.accumulate((n ** -1.5 for n in range(1, N + 1)), initial=0.0))
    h2 = array.array('d', itertools.accumulate((n ** -0.5 for n in range(1, N + 1)), initial=0.0))
    cum = list(itertools.accumulate(w / 2 ** k for k, w in enumerate(weights(), 1)))
    p, last = cum[-1], len(cum) - 1
    lq, rnd, log, bis = math.log(1 - p), rng.random, math.log, bisect.bisect_right
    curves, share = [], []
    for _ in range(PATHS):
        n = S = i = pos = 0
        total, curve = 0.0, []
        while n < N:
            g = int(log(1.0 - rnd()) / lq)               # number of steps -1 before the next jump
            end = min(n + g, N)
            if S > 1:                                     # positive part of the piece n+1, ..., end
                a, stop = n, min(end, n + S - 1)
                c = S + n                                 # S_m = c - m on this piece
                while i < len(POINTS) and POINTS[i] <= stop:
                    m = POINTS[i]
                    total += c * (h1[m] - h1[a]) - (h2[m] - h2[a]); a = m
                    curve.append(total); i += 1
                total += c * (h1[stop] - h1[a]) - (h2[stop] - h2[a])
                pos += max(0, stop - max(n, N // 2))
            while i < len(POINTS) and POINTS[i] <= end:
                curve.append(total); i += 1
            S -= end - n
            n = end
            if n < N:                                     # the jump
                n += 1
                S += 2 ** (min(bis(cum, rnd() * p), last) + 1) - 1
                if S > 0:
                    total += S * (h1[n] - h1[n - 1])
                    pos += n > N // 2
                if i < len(POINTS) and POINTS[i] == n:
                    curve.append(total); i += 1
        curves.append(curve); share.append(pos / (N / 2))
    return curves, share

def median(v):
    v = sorted(v); m = len(v)
    return (v[(m - 1) // 2] + v[m // 2]) / 2
