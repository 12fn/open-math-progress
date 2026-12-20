"""Check coordinate certificates using integer sets and an intrinsic shape test."""
from pathlib import Path
import sys

def require(ok, why):
    if not ok:
        raise ValueError(why)

def axis(cells):
    for row in {y for x,y in cells}:
        xs = sorted(x for x,y in cells if y==row)
        if len(xs)==5 and xs[-1]-xs[0]==4:
            return any(abs(y-row)==1 and x in (xs[1],xs[3]) for x,y in cells)
    return False

def verify(text):
    header,*rows=text.splitlines()
    side,width=map(int,header.split())
    require(0 < width < side and width*(2*side-width)==6*len(rows), 'dimensions or area')
    left={(x,y) for x in range(side) for y in range(side) if min(x,y)<width}
    for k,row in enumerate(rows,1):
        a=list(map(int,row.split()))
        require(len(a)==12,'line length')
        c=set(zip(a[::2],a[1::2]))
        require(len(c)==6 and (axis(c) or axis({(y,x) for x,y in c})),f'bad Y {k}')
        require(c<=left,f'overlap or protrusion {k}')
        left-=c
    require(not left,'uncovered cells')
    return side,width,len(rows)

if __name__=='__main__':
    s,w,k=verify(Path(sys.argv[1]).read_text())
    require([s,w,k]==list(map(int,sys.argv[2:])), 'different statement')
    print(f'OK W={s} w={w} n={k}')
