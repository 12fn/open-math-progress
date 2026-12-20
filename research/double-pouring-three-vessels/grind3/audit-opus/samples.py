"""Independent replay of sampled witnesses for N=50..55 with safe.cpp (audit-opus)."""
import random, subprocess, sys, time
SAFE = sys.argv[1]
which = sys.argv[2]
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 20261219)
def safe(a, b, c, M):
    r = subprocess.run([SAFE, str(a), str(b), str(c), str(M)], capture_output=True, text=True, timeout=3600)
    return r.returncode == 0, r.stdout.splitlines()[0]
def is_prime(n):
    if n < 2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def fam(n, a, p, d):
    r = -((a * p) // d)
    b = a * ((p * n) // d) + r * n
    return a, b, n - a - b
if which == 'thm1':
    q = 688650664411
    print('q prime:', is_prime(q), ' 5<q/2^37<5.6:', 5 * 2**37 < q < 28 * 2**37 / 5, flush=True)
    for e in range(0, 18):
        M = e + 37; n = q << e
        hi = (8265 * n) // 114688  # integer in (X-163, X]
        b = hi - ((hi - 123 * n) % 163)
        assert (b - 123 * n) % 163 == 0 and 114688 * b > 8265 * n - 163 * 114688
        t = time.time(); ok, out = safe(163, b, n - 163 - b, M)
        print('thm1 e=%d M=%d' % (e, M), 'OK' if ok else 'FAIL', out, '%.1fs' % (time.time() - t), flush=True)
elif which == 'bands':
    k = int(sys.argv[3])
    for K in range(38, 42):
        rows = [tuple(map(int, l.split())) for l in open(f'../b{K}.txt')]
        for (B, q, a, p, d) in random.sample(rows, k):
            assert B == 2**K and is_prime(q) and 5 * B < q < 5.6 * B
            for e in random.sample(range(0, 55 - K), 2) + [54 - K]:
                M = e + K; n = q << e
                a_, b, c = fam(n, a, p, d)
                ok, out = safe(a_, b, c, M)
                print(f'b{K} q={q} a={a} p/d={p}/{d} e={e} M={M}', 'OK' if ok else 'FAIL', out, flush=True)
elif which == 'gfam':
    # random primes in the bands NOT using the supplement: find a G family row giving a safe triple
    k = int(sys.argv[3])
    rows = []
    for f in ['chains.txt', 'more.txt', 'last.txt']:
        rows += [tuple(map(int, l.split())) for l in open('../../grind2/' + f)]
    sup = {}
    for K in range(38, 42):
        for l in open(f'../b{K}.txt'):
            B, q, a, p, d = map(int, l.split()); sup[q] = (a, p, d)
    for K in range(38, 42):
        B = 2**K; cnt = 0
        while cnt < k:
            q = random.randrange(5 * B + 1, (28 * B) // 5, 2)
            if not is_prime(q): continue
            cnt += 1
            e = 54 - K; M = 54; n = q << e
            binq = (10000 * q) // B
            cands = [r for r in rows if r[0] <= binq < r[1] and q % r[2] != 0]
            random.shuffle(cands)
            found = None; tried = 0
            for (L, J, a, p, d) in cands:
                tried += 1
                a_, b, c = fam(n, a, p, d)
                if b <= 0 or c <= 0: continue
                ok, out = safe(a_, b, c, M)
                if ok: found = (a, p, d); break
            print(f'gfam K={K} q={q} insupp={q in sup} rows_in_bin={len(cands)} tried={tried}', 'OK' if found else 'NONE-FOUND', found, flush=True)
