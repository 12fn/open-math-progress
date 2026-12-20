"""Verify the lower certificate without an LP solver or floating point."""
from pathlib import Path
import itertools
import sys
from check import costs, PAIRS, TEAMS, ROUNDS, require

def verify(path):
    data = costs()
    f = Path(path).read_text().splitlines()
    scale, nc = map(int, f[0].split())
    require(scale > 0 and nc >= 0, 'header')
    rows = [('pair',i,j) for i,j in sorted(PAIRS)] + [
        ('plays',r,i) for r in ROUNDS for i in TEAMS]
    n = len(rows)
    require(len(f)==1+n+nc, 'wrong row count')
    values = dict(zip(rows,map(int,f[1:1+n]),strict=True))
    adjustment = {row:{} for row in rows}
    bound = sum(values.values())
    for k,s in enumerate(f[1+n:]):
        y,*idx = map(int,s.split())
        require(y<=0, 'positive upper-constraint multiplier')
        require(len(idx)%2==1 and len(set(idx))==len(idx) and
                all(0<=i<n for i in idx), 'expected odd subset of row indices')
        bound += y * (len(idx)//2)
        for i in idx:
            adjustment[rows[i]][k] = y
    count = 0
    for h,a in itertools.permutations(TEAMS,2):
        for r in ROUNDS:
            e = ('pair',min(h,a),max(h,a))
            u,v = ('plays',r,h), ('plays',r,a)
            d1,d2,d3 = (adjustment[key] for key in (e,u,v))
            common = (d1.keys() & d2.keys()) | (d1.keys() & d3.keys()) | (d2.keys() & d3.keys())
            lhs = values[e]+values[u]+values[v]+sum(d1.get(k,d2.get(k)) for k in common)
            require(lhs <= scale*data[h,a,r], f'price exceeded for {(h,a,r)}')
            count += 1
    integer = -((-bound)//scale)
    require(integer>=8873, 'short of claimed bound')
    print(f'OK, {nc} cuts and {count} directed prices. Bound {bound}/{scale}, ceiling {integer}')
    return integer

if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parent/'certificates/lower.dual')
