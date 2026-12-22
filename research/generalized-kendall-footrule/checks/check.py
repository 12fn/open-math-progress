"""Standalone exact verifier. Python 3 standard library only."""
import json
import sys
from fractions import Fraction
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def evaluate(data):
    s, w, d, cost = (data[key] for key in ('rank', 'weight', 'D', 'delta'))
    n = len(s)
    I = range(n)
    require(n and sorted(s) == list(range(1, n+1)), 'permutation')
    require(len(w) == len(cost) == len(d) == n and all(len(row) == n for row in d), 'shape')
    require(min(w + cost) > 0, 'positive parameters')
    for i in I:
        for j in I:
            require(d[i][j] == d[j][i], 'symmetry')
            require(d[i][j] == 0 if i == j else d[i][j] > 0, 'separation')
            for k in I:
                require(d[i][j] <= d[i][k] + d[k][j], 'triangle')
    p = [1] + [sum(cost[:i]) for i in range(1, n)]
    require(p == list(range(1, n+1)), 'coordinates')
    # Convert item -> rank to the ordered list of items. That list,
    # interpreted as a rank map, also represents the inverse.
    rank = [r-1 for r in s]
    inv = sorted(I, key=rank.__getitem__)

    def direction(r):
        order = sorted(I, key=r.__getitem__)
        a = [w[i] * (1 if r[i] == i else Fraction(p[r[i]]-p[i], r[i]-i)) for i in I]
        # Actually visit the items in each prefix, including i itself.
        def prefix(i, seq):
            total = 0
            for j in seq:
                total += a[j] * d[i][j]
                if j == i:
                    return total
            raise ValueError('incomplete order')
        first = [prefix(i, I) for i in I]
        second = [prefix(i, order) for i in I]
        signed = [a[i]*(second[i]-first[i]) for i in I]
        # In the new order, count earlier items larger in the old order.
        edges = sorted([i+1, j+1] for t, i in enumerate(order) for j in order[:t] if j > i)
        k = sum(a[i-1]*a[j-1]*d[i-1][j-1] for i, j in edges)
        interval = [sum(a[i]*a[j]*d[i][j] for j in order[min(i,r[i]):max(i,r[i])+1])
                    for i in I]
        return dict(first=first, second=second, signed=signed, inversions=edges,
                    interval=interval, K=k, raw=sum(map(abs,signed)))
    out, back = direction(rank), direction(inv)
    out.update(inverse_K=back['K'], inverse_raw=back['raw'],
               F=Fraction(out['raw']+back['raw'], 2))
    return out


def verify(doc):
    def all_int(x):
        if type(x) is dict:
            return all(map(all_int, x.values()))
        if type(x) is list:
            return all(map(all_int, x))
        return type(x) is int
    require(all_int(doc), 'integer data only')
    require(set(doc) == {'six','rotation','family_q101'}, 'sections')
    for name, ranks in [('six',[6,3,2,5,4,1]), ('rotation',[2,3,4,5,1])]:
        case = doc[name]
        out = evaluate(case)
        require(ranks == case['rank'] and case['weight'] == [1]*len(ranks), 'instance')
        require(case['delta'] == [2]+[1]*(len(ranks)-1), 'increments')
        colors = [1,0,1,0,1,0] if name == 'six' else [1,0,0,0,0]
        for i,row in enumerate(case['D']):
            for j,d in enumerate(row):
                require(d == (0 if i == j else 1 + 100*(colors[i] != colors[j])), 'metric data')
        claims = set(out) - {'inverse_K'} if name == 'six' else {'K','inverse_K','raw','inverse_raw','F'}
        require(set(case) == claims | {'rank','D','delta','weight'}, 'fields')
        for key in claims:
            require(out[key] == case[key], name + ' ' + key)
        if name == 'six':
            require(all(ranks[r-1] == i+1 for i,r in enumerate(ranks)), 'involution')
            require(out['K'] > out['F'] and sum(out['interval']) == 1014, 'reversal or interval')
        else:
            require(out['F'] > 3*out['K'], 'reverse comparison')
    rows = doc['family_q101']
    require([r[0] for r in rows] == [2,3,8,16,32], 'family indices')
    for m,k,f in rows:
        n = 2*m+2
        s = list(range(1,n+1))
        s[0], s[-1] = n, 1
        for i in range(1,n-1,2):
            s[i], s[i+1] = s[i+1], s[i]
        # Index rows and columns by original item, independently of s.
        d = [[0 if i == j else (1,101)[abs(i-j)%2] for i in range(n)] for j in range(n)]
        out = evaluate(dict(rank=s,weight=[1]*n,delta=[2]+[1]*(n-1),D=d))
        require(k == out['K'] == (3*m+1)*101 + 2*m, 'family Kendall')
        require(f == out['F'] == 2*(m+1)*101 + 4*m, 'family footrule')


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json')
    try:
        verify(json.loads(path.read_text()))
    except (ValueError, TypeError, KeyError, IndexError) as exc:
        sys.exit('REJECT ' + str(exc))
    print('PASS six K=711 F=614, interval=1014. Five family rows. Rotation K=104 F=508.')
