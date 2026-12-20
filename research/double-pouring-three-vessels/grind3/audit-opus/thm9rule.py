"""Empirical failure rate of Theorem 9's single rule (a=2^(e-2), 5b=28q+h, h=7q mod 5a, |h|<5a/2)."""
import random, subprocess, sys
SAFE = sys.argv[1]; e = int(sys.argv[2]); M = int(sys.argv[3]); cnt = int(sys.argv[4])
random.seed(e * 1000 + M)
a = 2**(e - 2); K = M - e; B = 2**K; fails = []
for _ in range(cnt):
    q = random.randrange(5 * B + 1, (28 * B) // 5, 2)
    h = (7 * q) % (5 * a)
    if h > 5 * a // 2: h -= 5 * a
    assert (28 * q + h) % 5 == 0
    b = (28 * q + h) // 5; n = q << e
    assert (b - 7 * q) % a == 0
    try:
        r = subprocess.run([SAFE, str(a), str(b), str(n - a - b), str(M)], capture_output=True, text=True, timeout=600)
    except subprocess.TimeoutExpired:
        print('  timeout q=', q, flush=True); continue
    print('  q=%d %s' % (q, r.stdout.strip()[:100]), flush=True)
    if r.returncode != 0: fails.append((q, (q - 5 * B), r.stdout.strip()[:90]))
print(f'e={e} M={M} samples={cnt} failures={len(fails)}')
for f in fails[:8]: print('  ', f)
