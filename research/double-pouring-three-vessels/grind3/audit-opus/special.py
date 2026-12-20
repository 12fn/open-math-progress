"""Exceptional affine sums of Prop. 6 / Thm 11 at M<=54: test power-of-two choices and periodic affine rows."""
import subprocess, sys
from samples_util import is_prime
from fractions import Fraction
SAFE = sys.argv[1]
def safe(a, b, c, M):
    r = subprocess.run([SAFE, str(a), str(b), str(c), str(M)], capture_output=True, text=True)
    return r.returncode == 0
for e, tf, sf, af, mod, A0 in [(11, '../eleven.txt', '../special.txt', '../affine.txt', 2560, 512),
                               (12, '../twelve.txt', '../special12.txt', '../affine12.txt', 5120, 1024)]:
    tab = {}
    for l in open(tf):
        v = list(map(int, l.split())); tab[(v[0], v[1])] = list(zip(v[2::2], v[3::2]))
    spec = [tuple(map(int, l.split())) for l in open(sf)]
    aff = [tuple(map(int, l.split())) for l in open(af)]
    tested = 0
    for (Q, mu, A, B) in spec:
        lam = Fraction(A, 4) if A in (20, 21, 22) else Fraction(2723, 512)
        for M in range(e + 38, 61):
            if M % 4 != mu: continue
            U = 2**M; n = lam * U + (2**e) * B
            if n.denominator != 1: continue
            n = int(n); q = n >> e
            if n % (2**e) or q % 2 == 0 or q % mod != Q or not is_prime(q): continue
            pw = None
            for (C, h) in tab[(Q, mu)]:
                if (4 * C * q + h) % 5: continue
                b = (4 * C * q + h) // 5
                if safe(A0, b, n - A0 - b, M): pw = (C, h); break
            af_ok = None
            for row in aff:
                if row[0] != A: continue
                _, a, p, d, _ = row
                if q % a == 0: continue
                r = -((a * p) // d); b = a * ((p * n) // d) + r * n
                if b > 0 and n - a - b > 0 and safe(a, b, n - a - b, M): af_ok = row; break
            tested += 1
            print(f'e={e} M={M} A={A} B={B} q={q} pow2:{pw} affine:{af_ok}', 'OK' if (pw or af_ok) else 'FAIL', flush=True)
            break
    print('tested', tested)
