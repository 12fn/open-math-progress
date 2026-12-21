# all full rooted binary trees (unordered) with n vertices, n odd, as parent arrays
import sys
from functools import lru_cache
@lru_cache(None)
def shapes(leaves):
    if leaves == 1: return ('L',)
    out = set()
    for a in range(1, leaves//2+1):
        for x in shapes(a):
            for y in shapes(leaves-a):
                out.add('(' + ','.join(sorted([x, y])) + ')')
    return tuple(sorted(out))
def parents(s):
    par = []; cnt = [0]
    def parse(i, p):
        v = cnt[0]; cnt[0] += 1; par.append(p)
        if s[i] == 'L': return i+1
        i = parse(i+1, v); assert s[i] == ','
        i = parse(i+1, v); assert s[i] == ')'
        return i+1
    parse(0, -1); return par
for n in range(3, int(sys.argv[1])+1, 2):
    for s in shapes((n+1)//2):
        p = parents(s); print(n, s, ' '.join(map(str, p[1:])))
