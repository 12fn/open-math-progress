"""Independent brute-force check: claimed words never exceed their ratio vs exact OPT.
Does not import exact.py or base. Integer sizes, exact OPT by DP over bin-load multisets."""
import random, sys
from fractions import Fraction as Q

PLANS = {2: (Q(4,3), [1], [2,2,1]), 3: (Q(7,5), [1,2,3,3], [2,1,2,3,3])}

def label(pre, per, j):
    return pre[j] if j < len(pre) else per[(j-len(pre)) % len(per)]

def opt(p, m):
    states = {tuple([0]*m)}
    for x in p:
        new = set()
        for s in states:
            for i in range(m):
                t = list(s); t[i] += x; new.add(tuple(sorted(t)))
        best = min(max(s) for s in new)
        states = new
        if len(states) > 200000:  # prune dominated-ish: keep all; inputs kept small
            pass
    return min(max(s) for s in states)

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
worst = {}
for m, (r, pre, per) in PLANS.items():
    w = Q(0)
    for trial in range(4000):
        n = random.randint(1, 11 if m == 3 else 14)
        kind = random.random()
        if kind < 0.3:
            p = [random.randint(1, 60) for _ in range(n)]
        elif kind < 0.6:  # few big then many equal small
            b = random.randint(1, m+1)
            p = [random.randint(20, 60) for _ in range(b)] + [random.randint(1, 8)]*(n-b)
        else:  # few distinct levels
            lv = sorted(random.sample(range(1, 61), random.randint(1, m)), reverse=True)
            p = [random.choice(lv) for _ in range(n)]
        p.sort(reverse=True)
        loads = [0]*m
        for j, x in enumerate(p):
            loads[label(pre, per, j)-1] += x
        ratio = Q(max(loads), opt(p, m))
        w = max(w, ratio)
        if ratio > r:
            print("VIOLATION", m, p, ratio); sys.exit(1)
    worst[m] = w
    print(f"m={m} claimed {r} worst found {w} ({float(w):.4f}) over 4000 lists")
