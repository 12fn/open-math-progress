"""Read the typeset witnesses themselves. No input from the search programs."""
from pathlib import Path
from collections import defaultdict
from itertools import combinations_with_replacement
import re

stock=set(combinations_with_replacement(range(7),2))

def check(n,body):
    records=body.splitlines()
    assert len(records)==n+3
    tiles=defaultdict(list)
    holes=set()
    board={}
    rows=[]
    for r,line in enumerate(records[:n]):
        data,total=line.split('|')
        rows.append(int(total))
        cells=data.split()
        assert len(cells)==n
        for c,s in enumerate(cells):
            if s=='..':
                holes.add((r,c))
                board[r,c]=0
            else:
                assert re.fullmatch('[A-Za-z][0-6]',s)
                tiles[s[0]].append((r,c))
                board[r,c]=int(s[1])
    used=set()
    for pair in tiles.values():
        a,b=pair
        assert abs(a[0]-b[0])+abs(a[1]-b[1])==1
        label=tuple(sorted((board[a],board[b])))
        assert label in stock and label not in used
        used.add(label)
    if n<8:
        assert holes=={(n//2,n//2)}
    else:
        assert used==stock
        if n==8:
            assert holes=={(r,c) for h in [(0,7),(3,4)] for r in h for c in h}
    assert {(c,n-1-r) for r,c in holes}==holes
    assert 2*len(used)+len(holes)==n*n
    sums=[]
    for predicate in (lambda r,c,i:r==i,lambda r,c,i:c==i):
        for i in range(n):
            sums.append(sum(x for (r,c),x in board.items() if predicate(r,c,i)))
    sums.append(sum(x for (r,c),x in board.items() if r==c))
    sums.append(sum(x for (r,c),x in board.items() if r+c==n-1))
    assert sorted(sums)==list(range(min(sums),min(sums)+2*n+2))
    assert records[-1].split()[0]=='Diagonals'
    assert sums==rows+list(map(int,records[-2].split()+records[-1].split()[1:]))
    return len(used),min(sums),max(sums),sums[-2:]

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    src=Path(__file__).with_name('LAYOUTS.md').read_text()
    cases=re.findall(r'## Order (\d+) · sums (\d+) through (\d+)\n\n```\n([^`]+)```',src)
    assert [int(c[0]) for c in cases]==[5,7,8,9,10,11,12,13]
    for size,lo,hi,body in cases:
        count,s,t,diag=check(int(size),body)
        assert (s,t)==(int(lo),int(hi))
        print(size,count,s,t,*diag)
