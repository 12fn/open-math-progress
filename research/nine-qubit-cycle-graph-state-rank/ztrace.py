"""Exhaustive test for the trace condition in proof section 10."""
from itertools import product, combinations, combinations_with_replacement
import records
from zsupports import choices, free, projections, hits, cuts, dependent


def edge(s,t,e,f):
    # e and f mark the nonregular indices.
    for k,A in enumerate(cuts):
        ij = hits(tuple(s[p] if p in A else t[p] for p in range(8)))
        ji = hits(tuple(t[p] if p in A else s[p] for p in range(8)))
        if e and f:
            if not ij or not ji:
                return False
        elif ij==ji==1:
            return False
        if k==5:
            # On 1347 the column line of D is supported precisely on
            # the two L-bad terms. Diagonal entries determine the
            # corresponding entries of its row factor.
            if ij==1 and (s[2]!=free or (t[2]==free and not f)):
                return False
            if ji==1 and (t[2]!=free or (s[2]==free and not e)):
                return False
            if s[2]==t[2]==free and ((f and not ij) or (e and not ji)):
                return False
    return True


def rank_test(group):
    for j,B in enumerate(zip(*(cols[t] for t in group))):
        good,bad = zip(*B)
        if len(set().union(*good)) < len(group):
            return False
        bound = 1 if j in (3,5,8) else 2
        if len(group)==bound+1 and not dependent(bad):
            return False
    return True


def types():
    for s in choices[:2]:
        for r in product(choices,repeat=7):
            t = (s,)+r
            if hits(t) and all(p for p,w in projections(t)):
                yield t


def groups(second):
    # Normalize the shared bits of the two bad terms at 1 and 7 to 0.
    bad = [t for t in cols if t[2]==t[3]==free and t[0]==t[6]==choices[0]]
    aligned = [t for t in bad if t[1]==t[0] and t[6]==t[7]]
    good = [t for t in cols if free not in t[:4] and t[1]==t[0] and t[6]==t[7]!=free]
    for a in (aligned if second else bad):
        for b in aligned:
            if not edge(a,b,True,second) or not rank_test((a,b)):
                continue
            pool = [t for t in good if edge(a,t,True,False) and edge(b,t,second,False)
                    and rank_test((a,t)) and rank_test((b,t)) and rank_test((a,b,t))]
            for c,d in combinations_with_replacement(pool,2):
                g = a,b,c,d
                if any(sum(t[p]!=free for t in g)>2 for p in (4,5)):
                    continue
                if edge(c,d,False,False) and all(rank_test(G) for G in ((c,d),(a,c,d),(b,c,d),g)):
                    yield g


if __name__=='__main__':
    cols = {t:tuple(projections(t)) for t in types()}
    counts = []
    lines = []
    for second in (False,True):
        count = 0
        for a,b,c,d in groups(second):
            count += 1
            lines.append(str(1+int(second))+' '+records.zgroup((a,b,c,d)))
            assert all(t[4]==t[5]==free and t[6]==t[7]==choices[0] for t in (a,b,c,d))
            assert c[0]==d[0]==choices[1] and c[3].isdisjoint(d[3])
        counts.append(count)
    print("Z trace test, remaining patterns before the last swap:", counts)
    records.check('trace',lines)
    assert counts==[2,1]
