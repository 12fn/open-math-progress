"""Cross-check safe.cpp against exhaustive DFS on random small triples."""
import random, subprocess, sys
SAFE = sys.argv[1]
def has_tie(t, M):
    st = {tuple(sorted(t))}
    for d in range(M + 1):
        nxt = set()
        for (x, y, z) in st:
            if x == y or y == z or x == z: return True
            if d < M:
                v = (x, y, z)
                for i in range(3):
                    for j in range(i + 1, 3):
                        p, q, o = v[i], v[j], v[3 - i - j]
                        if p > q: p, q = q, p
                        nxt.add(tuple(sorted((2 * p, q - p, o))))
        st = nxt
    return False
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
bad = spur = agree = 0
for it in range(int(sys.argv[3]) if len(sys.argv) > 3 else 3000):
    M = random.randint(1, 11)
    n = random.randint(6, 4000)
    a = random.randint(1, max(1, n // random.choice([3, 10, 50, 300])))
    b = random.randint(1, n - a - 1)
    c = n - a - b
    if c <= 0: continue
    br = has_tie((a, b, c), M)
    r = subprocess.run([SAFE, str(a), str(b), str(c), str(M)], capture_output=True, text=True)
    ck = r.returncode == 1
    if br and not ck: bad += 1; print('UNSOUND', a, b, c, M)
    elif ck and not br: spur += 1
    else: agree += 1
print('agree', agree, 'spurious_hits', spur, 'UNSOUND', bad)
