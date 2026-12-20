#!/usr/bin/env python3
"""Validate raw witnesses by all pairs, reconcile exact searches, write optima.tsv."""
from itertools import combinations, groupby
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(ok, context):
    if not ok:
        raise AssertionError(context)


def witness(k, m, cols, h):
    pts = [(x, y) for x, col in enumerate(cols) for y in col]
    require(all(len(col)==m for col in cols), (k,m,cols))
    require(all(0 <= y < h for _, y in pts), (h, cols))
    for (x, y), (a, b) in combinations(pts, 2):
        require(abs(y-b) >= k+1-abs(x-a), (k, (x,y), (a,b)))
    return max(y for _,y in pts)-min(y for _,y in pts)


def read(filename, k, m):
    opt, maximum = {}, {}
    for record in (HERE / filename).read_text().splitlines():
        a,b,index,mode,value,total,*vectors = record.split()
        require((int(a),int(b))==(k,m) and int(total)>0, record)
        cols=[list(map(int,col.split(','))) for col in vectors]
        i,v=int(index), int(value)
        if mode=='min_span':
            require(i==len(cols)==len(opt)+1 and not maximum, record)
            require(witness(k,m,cols,v+1)==v, record)
            opt[i]=v
        else:
            require(mode=='max' and v==len(cols) and i not in maximum, record)
            witness(k,m,cols,i)
            maximum[i]=v
    return opt, maximum


def solve(k,m,direct):
    s=((k+1)**2+1)//2
    upper=m*s-1
    opt, maximum=read(('p' if direct else 'v')+f'{k}{m}.txt',k,m)
    width=len(opt)
    if direct:
        require(width==0, (k,m,opt))
        low=(m-1)*(k+1)+1
    else:
        require(width>=k, (k,m,opt))
        low=opt[width]+1
    require(list(maximum)==list(range(low,upper+1)), (k,m,maximum))
    require(list(maximum.values())==sorted(maximum.values()), (k,m,maximum))
    require(maximum[low]>=width, (k,m,maximum))
    # Exactly invert monotone feasibility, using only the modular upper bound
    # at n past the longest path in upper rows.
    first=maximum[upper]+1
    for n in range(width+1,first):
        opt[n]=min(h-1 for h,limit in maximum.items() if n<=limit)
    opt[first]=upper
    require(list(opt.values())==sorted(opt.values()), (k,m,opt))
    d=k+1
    cols=[[s*j+(d*i)%s for j in range(m)] for i in range(first)]
    require(witness(k,m,cols,upper+1)==upper, (k,m,first))
    require(first <= ((104*m+223 if k==4 else 600*m+2268) if m>1 else s), (k,m))
    return opt


def compact(opt):
    parts=[]
    for value, ns in groupby(opt, key=opt.get):
        indices=list(ns)
        a,b=indices[0],indices[-1]
        interval=f'{a}+' if b==len(opt) else str(a) if a==b else f'{a}-{b}'
        parts.append(f'{interval}={value}')
    return '  '.join(parts)


if __name__=='__main__':
    data=['k\tm\tn\tlambda\tconstant_from_here']
    for k, limit, dual in [(4,9,4),(6,5,2)]:
        for m in range(1,limit+1):
            opt=solve(k,m,False)
            if m<=dual:
                other=solve(k,m,True)
                require(other==opt,(k,m,other,opt))
            print(k,m,'both' if m<=dual else 'sorted',compact(opt))
            data.extend(f'{k}\t{m}\t{n}\t{val}\t{int(n==len(opt))}' for n,val in opt.items())
    (HERE/'optima.tsv').write_text('\n'.join(data)+'\n')
