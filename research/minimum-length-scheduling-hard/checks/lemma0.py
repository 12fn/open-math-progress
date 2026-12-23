"""Lemma 0: 3-PARTITION turned into total weighted tardiness.  Exact integers.   python3 lemma0.py [--altered]
--altered gives the separating jobs weight 1 instead of 2; the statement is then false."""
import random
import sys

weight = 2
if sys.argv[1:] == ["--altered"]:
    weight = 1
elif len(sys.argv) != 1:
    print("usage: python3 lemma0.py [--altered]", file=sys.stderr)
    sys.exit(64)


def least_tardiness(jobs):                      # jobs (p, w, d); dynamic programming over subsets
    m = len(jobs)
    time = [0] * (1 << m)
    best = [0] + [None] * ((1 << m) - 1)
    for s in range(1, 1 << m):
        low = (s & -s).bit_length() - 1
        time[s] = time[s & (s - 1)] + jobs[low][0]
        best[s] = min(best[s & ~(1 << i)] + jobs[i][1] * max(0, time[s] - jobs[i][2]) for i in range(m) if s >> i & 1)
    return best[-1]


def splits(x, b):                               # can x be cut into sets of sum b?
    if not x:
        return True
    first, rest = x[0], x[1:]
    m = len(rest)
    for s in range(1 << m):
        if first + sum(rest[i] for i in range(m) if s >> i & 1) == b:
            if splits([rest[i] for i in range(m) if not s >> i & 1], b):
                return True
    return False


rng = random.Random(3)
count = {(n, yes): 0 for n in (2, 3) for yes in (True, False)}
while min(count.values()) < 8:
    n = rng.choice([2, 3])
    b = rng.randint(9, 24)
    x = [rng.randint(b // 4 + 1, (b - 1) // 2) for _ in range(3 * n)]
    if sum(x) != n * b or not all(4 * v > b > 2 * v for v in x):
        continue
    yes = splits(x, b)
    if count[n, yes] >= 8:
        continue
    jobs = [(v, v, 0) for v in x] + [(1, weight, k * (b + 1)) for k in range(1, n)]
    S0 = sum(v * v for v in x) + sum(x[i] * x[j] for i in range(3 * n) for j in range(i))
    K = S0 + sum((n - k) * b for k in range(1, n))
    opt = least_tardiness(jobs)
    if not (opt >= K and (opt == K) == yes):
        print("FAIL: least weighted tardiness", opt, "against K =", K, "for", x, "b =", b, "partition:", yes)
        sys.exit(1)
    count[n, yes] += 1
print("Lemma 0: 16 instances with a partition and 16 without (6 or 9 numbers), all decided correctly")
