import random, sys
sys.path.insert(0, '.')
from hult import modp
p = (1 << 61) - 1
rows = [list(map(int, l.split())) for l in open('../certificates/joint64.tsv').read().split('\n')[1:] if l.strip()]
print('entries', len(rows), 'sum ok', sum(r[3] for r in rows) == 2**63 * __import__('math').factorial(63))
random.seed(2026)
for t in range(4):
    u, v, w = (random.randrange(p) for _ in range(3))
    lhs = sum(c * pow(u, o, p) * pow(v, a, p) * pow(w, b, p) for o, a, b, c in rows) % p
    rhs = modp(64, u, v, w, p)
    print('point', t, lhs == rhs)
