"""Expand the explicit constructions and use check.py on every size in sample intervals."""
from itertools import product
from pathlib import Path
from check import verify, require

def read(name):
    return [tuple(map(int,w.split())) for w in Path('cert',name).read_text().splitlines()]

def expand(group,rows):
    return [tuple(group[x] for x in w) for w in rows]

def fill(q,groups,outer,low,high,lo,hi):
    require((len(outer)+len(groups)*low,len(outer)+len(groups)*high)==(lo,hi),'endpoints')
    for m in range(lo,hi+1):
        left=m-lo
        C=list(outer)
        for g in groups:
            d=min(high-low,left)
            C.extend(expand(g,read(f'5-{len(g)}-{low+d}')))
            left-=d
        verify(5,q,m,C)
    # Keep all words legal and the cardinality fixed.
    try:verify(5,q,hi,C[:-1]+[C[0]])
    except ValueError:print(q,lo,hi,'verified, duplicate rejected')
    else:raise RuntimeError('mutation survived')

def power(a):
    pts=list(product(range(5),repeat=a))
    index={x:i for i,x in enumerate(pts)}
    groups=[];outer=[]
    for v in pts[1:]:
        j=next(i for i,x in enumerate(v) if x)
        if v[j]!=1:continue
        for p in pts:
            if p[j]:continue
            line=tuple(index[tuple((x+i*y)%5 for x,y in zip(p,v))] for i in range(5))
            if j==a-1:groups.append(line)
            else:outer.extend([line,line[::-1]])
    q=5**a
    fill(q,groups,outer,4,7,q*(q+3)//10,q*(q+9)//10)

def forty_five():
    # Affine functions on F3[t]/(t^2+1).
    def eval9(x,y,c):
        a,b=x%3,x//3
        d,e=y%3,y//3
        f,g=c%3,c//3
        return (a+d*f-e*g)%3+3*((b+d*g+e*f)%3)
    outer=[]
    for x,y in product(range(9),repeat=2):
        w=tuple(i*9+eval9(x,y,i) for i in range(5))
        outer.extend([w,w[::-1]])
    fill(45,[list(range(i,i+9)) for i in range(0,45,9)],outer,9,15,207,237)
    outer=[tuple((x+i)%45 for x in w) for w in read('frame') for i in range(45)]
    fill(45,[list(range(i,45,9)) for i in range(9)],outer,4,7,216,243)

if __name__=='__main__':
    forty_five()
    power(2)
    power(3)
