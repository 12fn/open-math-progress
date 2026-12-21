"""The Z group support check, proof section 9. No numerical rank estimates."""
from itertools import product, combinations, combinations_with_replacement
from functools import cache
from collections import Counter
import records
from supports import dependent

bits = (0,1)
free = frozenset(bits)
choices = (frozenset([0]),frozenset([1]),free)
# Sites 1..8 in axes X Z X Z Z X Z X
codes = tuple((a,a,x,a^x,b^y,y,b,b) for a,b,x,y in product(bits,repeat=4))
cuts = [tuple(int(i)-1 for i in s) for s in '1246 1247 1256 1257 1346 1347 1356'.split()]
# (side, active positions on it, bound on wrong dimension)
checks = [('1246','12',0), ('1247','12',0), ('1256','12',0), ('1257','12',0),
          ('1346','134',3), ('1347','134',1), ('2568','568',2), ('3568','568',3),
          ('2478','78',1), ('2578','78',2), ('3578','78',3), ('3478','78',3)]


def projections(t):
    for A,active,_ in checks:
        good,bad = set(),set()
        for p in product(*(t[int(i)-1] for i in A)):
            parity = sum(p[A.index(i)] for i in active) % 2
            (good,bad)[parity].add(p)
        yield good,bad


@cache
def hits(t):
    return sum(all(v in s for v,s in zip(c,t)) for c in codes)


def states():
    for a in choices[:2]:
        for r in product(choices, repeat=6):
            t = (a,a)+r
            if hits(t) and all(h for h,w in projections(t)):
                yield t


def rank_test(g):
    for (_,_,bound),group in zip(checks,zip(*(cols[i] for i in g))):
        good,bad = zip(*group)
        if len(set().union(*good)) < len(g):
            return False
        if len(g)==bound+1 and not dependent(bad):
            return False
    return True


def allowed(i,j):
    s,t = ts[i],ts[j]
    for k,A in enumerate(cuts):
        ij = hits(tuple(s[p] if p in A else t[p] for p in range(8)))==1
        ji = hits(tuple(t[p] if p in A else s[p] for p in range(8)))==1
        if ij and ji:
            return False
        if k==3 and (ij or ji):        # 1257
            return False
        if k==5:                      # 1347
            a,b = cols[i][5][1],cols[j][5][1]
            if ij and (not a or b) or ji and (not b or a):
                return False
        if k==6:                      # 1356
            a,b = cols[i][8][1],cols[j][8][1]
            if (a or b) and (ij and (not b or a) or ji and (not a or b)):
                return False
    return rank_test((i,j))


def groups():
    # adj includes loops if the tests permit a pair of equal types.
    adj = [set() for t in ts]
    for i,j in combinations_with_replacement(range(len(ts)),2):
        if allowed(i,j):
            adj[i].add(j)
            adj[j].add(i)
    for a in good:
        for b in adj[a] & good:
            ab = adj[a] & adj[b]
            for c in ab:
                if not rank_test((a,b,c)):
                    continue
                for d in ab & adj[c] & bad:
                    g = (a,b,c,d)
                    if c in bad:
                        if not (ts[c][2]==free and ts[c][3]!=free
                                and ts[d][3]==free and ts[d][2]!=free):
                            continue
                        if ts[c][6]==free or ts[d][6]==free:
                            continue
                    elif ts[d][2]!=free or ts[d][3]!=free:
                        continue
                    if any(all(ts[i][p]!=free for i in g) for p in [4,5]):
                        continue
                    if (any(cols[i][8][1] for i in g)
                        and any(sum(ts[i][p]!=free for i in g)>2 for p in [4,5])):
                        continue
                    if all(rank_test(s) for s in combinations(g,3)) and rank_test(g):
                        yield g


def classify(g):
    if len(set(g)) < 4:
        for i,j in combinations(g,2):
            if i==j:
                assert i in good and ts[i][6]==free
        return 'repeat'
    if all(ts[i][4]==ts[i][5]==free for i in g):
        assert ts[g[0]][7]!=free and len({ts[i][7] for i in g})==1
        assert len({ts[i][0] for i in g})==2
        assert any(ts[i][0]==ts[j][0] and ts[i][3].isdisjoint(ts[j][3])
                   and i in good and j in good for i,j in combinations(g,2))
        return 'I'
    assert len(set(g)&bad)==1
    d = g[-1]
    assert all(s==free for s in ts[d][2:])
    A = [i for i in g if ts[i][0]!=ts[d][0]]
    C = [i for i in g[:-1] if i not in A]
    assert all(all(s!=free for s in ts[i]) for i in A)
    assert len(A) in [1,2]
    if len(A)==2:
        assert ts[A[0]][7]!=ts[A[1]][7]
        return 'II'
    assert all(ts[i][4]==ts[i][5]==free and ts[i][6]==ts[i][7]!=free for i in C)
    i,j = C
    assert ts[i][7]!=ts[j][7] and ts[i][2]==ts[j][2]
    return 'III'


if __name__=='__main__':
    ts = list(states())
    cols = [list(projections(t)) for t in ts]
    bad = {i for i in range(len(ts)) if cols[i][5][1]}
    good = set(range(len(ts)))-bad
    counts = Counter()
    lines = []
    for g in groups():
        name = classify(g)
        counts[name] += 1
        lines.append(name+' '+records.zgroup(ts[i] for i in g))
    records.check('z',lines)
    assert counts['repeat']==664
    print("Z size four:", len(ts), "types, final cases", dict(counts))
    assert len(ts)==714 and counts['I']==288 and counts['II']==counts['III']==96
