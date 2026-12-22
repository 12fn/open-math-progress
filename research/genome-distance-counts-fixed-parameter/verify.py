"""Exact finite comparisons. Run with python3 -B verify.py."""
from collections import Counter
from pathlib import Path
from itertools import product
from math import prod
from base import distances
from boxes import boxes, complete, dot, reduce_vector
from evaluate import parameters, residual
from fpt import rows, small_residual


def require(ok,label):
    if not ok:
        raise AssertionError(label)


def check_families():
    for q in (3,4,5,6):
        bound = {3:64,4:128,5:16,6:15}[q]
        cols,scores,rules = complete(q)
        seen = {}
        for box in boxes(q):
            for m in range(bound+1):
                for l in parameters(box,m):
                    b,v = box.translate(l)
                    require(b not in seen,('duplicate',q,b))
                    seen[b] = v
        count = 0
        for b in product(range(bound+1),repeat=q-2):
            if sum(b)>bound:
                continue
            count += 1
            s = dot(scores,reduce_vector(b+(0,)*(len(cols)-len(b)),rules))
            require(seen[b]==s,('normal form',q,b))
            if q==3:
                require(s==b[0]//2,b)
            elif q==4:
                require(s==min(b)+max(0,b[1]-b[0])//3,b)
        require(count==len(seen),q)
        print(f'q={q}  {len(rules)} rules  {len(boxes(q))} boxes  {count} inventories')
    for q,n in ((3,18),(4,18),(5,12)):
        stats = {}
        a,z = residual(n,q,check=True,stats=stats)
        require((a,z)==small_residual(n,q),('direct residual',q,n))
        print('moment check',n,q,stats)


def read_tables():
    out = {}
    for line in Path('base/certificates/rows.tsv').read_text().splitlines()[1:]:
        n,k,h,*row = map(int,line.split())
        tab = out.setdefault((n,k),[None]*n)
        require(tab[h-1] is None and len(row)==n,('stored',n,k,h))
        tab[h-1] = row
    return out


def read_bfs():
    out = {}
    for f in Path('base/audit-opus/out').glob('bfs_*.txt'):
        _,n,k = f.stem.split('_')
        n,k = int(n),int(k)
        tab = out[n,k] = [[0]*n for _ in range(n)]
        for line in f.read_text().splitlines():
            v,h,_,d = line.split()
            tab[int(h)-1][int(d)] += int(v)
        require(sum(map(sum,tab))==prod(range(1,2*n,2)),f)
    return out


def compare(a,b,n,k,source):
    require(len(a)==len(b)==n,(source,n,k))
    for h,(r,t) in enumerate(zip(a,b),1):
        require(len(r)==len(t)==n,(source,n,k,h))
        for d,(x,y) in enumerate(zip(r,t)):
            require(x==y,(source,n,k,h,d,x,y))


def main():
    check_families()
    stored,bfs = read_tables(),read_bfs()
    require(len(stored)==64 and len(bfs)==27,'archive size')
    todo = {(n,k) for n in range(1,21) for k in range(2,n+2)} | set(stored) | set(bfs)
    todo.update((n,n+97) for n in (1,2,5,11,20,32,64))
    todo.update((n,k) for n in range(1,6) for k in range(2,7))
    tables = cells = 0
    for n in sorted(set(n for n,k in todo)):
        weights = distances.moments(n)
        ks = sorted(k for i,k in todo if n==i)
        for k in ks:
            expected = distances.rows(n,k,weights=weights)
            actual = rows(n,k,weights)
            compare(actual,expected,n,k,'base')
            tables += 1
            cells += n*n
            if k>=n and k<=6:
                compare(rows(n,k,weights,force=True),expected,n,k,'shortcut disabled')
            if (n,k) in [(12,4),(10,5),(8,6)]:
                forced = rows(n,k,weights,force=True,check=True,center=(1,)*(k-2))
                compare(forced,expected,n,k,'all-ones center')
            for title,ref in [('archive',stored),('BFS',bfs)]:
                if (n,k) in ref:
                    compare(actual,ref.pop((n,k)),n,k,title)
            print(f'n={n} k={k}  {n*n} cells OK',flush=True)
    require(not stored and not bfs,'unread references')
    print(f'PASS {tables} parameter pairs, {cells} cells, all 64 stored tables and 27 BFS files')


if __name__=='__main__':
    main()
