"""Compare own enumeration logs with the author's small.txt: count, value, winning orbit."""
import ast
import itertools
import re
import sys

own = {}
for f in sys.argv[2:]:
    for line in open(f):
        g = re.match(r'(\d+) (\d+) (\d+) (\S+) (\{.*?\})', line)
        if g:
            own[int(g[1]), int(g[2])] = (int(g[3]), float(g[4]), ast.literal_eval(g[5]))


def orb(m, cnt):
    return min(tuple(sorted((''.join(k[p[i]] for i in range(m)), v) for k, v in cnt.items()))
               for p in ((0,) + q for q in itertools.permutations(range(1, m))))


seen = bad = 0
for line in open(sys.argv[1]):
    g = re.match(r'(\d+) (\d+) (\d+) (\(.*?\)) \[(\S+), (\S+)\]', line)
    m, n, c = int(g[1]), int(g[2]), int(g[3])
    if (m, n) not in own:
        print('missing', m, n)
        bad += 1
        continue
    cnt = {}
    for S in ast.literal_eval(g[4]):
        k = ''.join(str(S >> i & 1) for i in range(m))
        cnt[k] = cnt.get(k, 0) + 1
    o = own[m, n]
    ok = c == o[0] and abs(float(g[5]) - o[1]) < 1e-8 and orb(m, cnt) == orb(m, o[2])
    seen += 1
    bad += not ok
    if not ok:
        print('MISMATCH', line.strip(), o)
print('compared', seen, 'bad', bad)
