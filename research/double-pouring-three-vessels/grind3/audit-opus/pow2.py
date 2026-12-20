"""Sample random prime q at e=11,12 and M up to 54; check that some power-of-two choice
(a=2^(e-2), 5b=4Cq+h) from eleven.txt / twelve.txt is M-safe by safe.cpp."""
import random, subprocess, sys
sys.path.insert(0, '.')
SAFE = sys.argv[1]; per = int(sys.argv[2])
random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 5)
from samples_util import is_prime
def safe(a, b, c, M):
    r = subprocess.run([SAFE, str(a), str(b), str(c), str(M)], capture_output=True, text=True)
    return r.returncode == 0
for e, fname, mod, A in [(11, '../eleven.txt', 2560, 512), (12, '../twelve.txt', 5120, 1024)]:
    tab = {}
    for l in open(fname):
        v = list(map(int, l.split())); tab[(v[0], v[1])] = list(zip(v[2::2], v[3::2]))
    spec = set(tuple(map(int, l.split())) for l in open('../special.txt' if e == 11 else '../special12.txt'))
    for M in range(e + 40, 55):
        K = M - e; cnt = 0
        while cnt < per:
            q = random.randrange(5 * 2**K + 1, (28 * 2**K) // 5, 2)
            if not is_prime(q): continue
            cnt += 1
            n = q << e; Q = q % mod; mu = M % 4
            choices = tab.get((Q, mu))
            if choices is None: print('NO GROUP', e, M, q); continue
            good = None
            for (C, h) in choices:
                if (4 * C * q + h) % 5: continue
                b = (4 * C * q + h) // 5
                if b <= 0 or n - A - b <= 0: continue
                if safe(A, b, n - A - b, M): good = (C, h); break
            # is n one of the permitted exceptions?
            exc = [s for s in spec if s[0] == Q and s[1] == mu]
            print(f'e={e} M={M} q={q} Q={Q} choices={len(choices)}', 'OK' if good else 'NONE', good, 'exc_rows' if exc else '', flush=True)
