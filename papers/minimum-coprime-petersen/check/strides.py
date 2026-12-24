"""The certificates for the strides 1, 3, 5, 7: complete cycles for n < 250, starting pieces for r = 40..249,
the block of 210 columns, all joins, and the matchings for 1 <= m <= 511.

stride*.json holds four lists. closed[r-2s-1] and open[r-40] list labels in the order v_0, u_0, v_1, u_1, ...
even[i] and odd[i] are the numbers E_i and O_i of the paper."""
import json
from math import gcd, prod

def nested(a, b):
    """Labels a[0..M-1], positions with products b[0..M-1]. For every m <= M in turn, a perfect matching of the
    first m labels with the first m positions. Fails if there is none. Returns the last one: position -> label."""
    to = []
    for j, x in enumerate(a):
        if gcd(x, b[j]) == 1:                               # give the new label to the new position
            to.append(j)
            continue
        for k, l in enumerate(to):                          # or exchange with one earlier position
            if gcd(x, b[k]) == 1 and gcd(a[l], b[j]) == 1:
                to[k] = j
                to.append(l)
                break
        else:                                               # or search an augmenting path
            owner, seen = {l: k for k, l in enumerate(to)}, set()
            def augment(k):
                for l in range(j+1):
                    if l not in seen and gcd(a[l], b[k]) == 1:
                        seen.add(l)
                        if l not in owner or augment(owner[l]):
                            owner[l] = k
                            return True
                return False
            assert augment(j), 'no perfect matching'
            to = sorted(owner, key=owner.__getitem__)
            assert len(to) == j+1 and all(gcd(a[l], b[k]) == 1 for k, l in enumerate(to))
    return to

def check(s):
    d = json.load(open(f'stride{s}.json'))
    E, O = d['even'], d['odd']
    assert sorted(E) == list(range(2, 421, 2)) and sorted(O) == list(range(1, 420, 2))
    assert len(d['closed']) == 249-2*s and len(d['open']) == 210
    cuts = set()
    for kind, first in (('closed', 2*s+1), ('open', 40)):
        for r, x in enumerate(d[kind], first):
            C = 2*r+s*(r % 2)
            assert len(x) == len(set(x)) == 2*r and min(x) > 0 and max(x) <= C
            for i in range(r):
                assert gcd(x[2*i], x[2*i+1]) == 1
                for ring, step in ((0, 1), (1, s)):
                    a, b = x[2*i+ring], x[2*((i+step) % r)+ring]
                    if i+step < r or kind == 'closed':
                        assert gcd(a, b) == 1
                    else:                                   # the edge is cut open and meets the first and last block
                        assert 210**10 % a == 210**10 % b == 0
                        for label, place in ((a, i+step-r), (b, 210+i-r)):
                            base = (E if ring == place % 2 else O)[place]
                            assert gcd(base, 105) == 1 and (label % 2 or base % 2)
            if kind == 'open': cuts.add(C)
    shapes = 0
    for i, o in enumerate(O):
        step = 1 if i % 2 else s
        near = [(E[t % 210], t//210) for t in (i, i-step, i+step)]
        assert all(gcd(o, e, 105) == 1 for e, z in near)
        starts = {tuple((C-x)//420+1 for x in [o]+[e for e, z in near]) for C in cuts}
        for A, *B in starts:
            a = [o+420*(A+j) for j in range(511)]
            b = [prod(e+420*(t+j+z) for (e, z), t in zip(near, B) if j+z >= 0) for j in range(511)]
            nested(a, b)
            shapes += 1
    print(f's={s}: complete cycles for n = {2*s+1} to 249, starting pieces for r = 40 to 249, block and joins,',
          shapes, 'matching problems for each m from 1 to 511: ok', flush=True)

if __name__ == '__main__':
    for s in (1, 3, 5, 7): check(s)
