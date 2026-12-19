#!/usr/bin/env python3
"""Independent integer computations. Run before large.cpp to create its cross-check."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
from hashlib import sha256

HERE = Path(__file__).resolve().parent
# Transcribed from the versioned PDF, p. 29. Second offsets are the extra claims.
CASES = { (5,2,2):(10,15), (4,4,5):(10,15), (1,2,2):(10,15),
          (3,1,6):(10,15), (4,1,5):(10,15), (5,3,2):(20,5),
          (4,5,5):(20,5), (1,3,2):(20,5), (4,1,9):(20,5) }
EXACT, PARTITIONS, LITERAL = 5000, 50, 4


def require(x, *message):
    if not x:
        raise ValueError(message)


def objects(r, s, k, bound):
    """Canonical increasing triples (size, component, color), then overline bit.
    Sorting is a choice of representative for identical copies. Enumerate
    actual decorated tuples, with a first copy for each distinct triple."""
    labels = [(v,i,c) for v in range(1,bound+1) for i in range(1,k+1)
              for c in range(1, (s if v%2 else r)+1)]
    def grow(prefix, last, weight):
        yield weight, prefix
        for j in range(max(0,last),len(labels)):
            v,i,c = labels[j]
            if weight+v > bound:
                break
            for marked in range(1 + (j != last)):
                yield from grow(prefix+((v,i,c,marked),),j,weight+v)
    yield from grow((),-1,0)


@cache
def decorations(t, colors):
    # List all possible color multisets on the t copies, then independently
    # mark the first copy of each represented color or leave it unmarked.
    return sum(1 << len(set(x)) for x in
               combinations_with_replacement(range(colors), t))


def components(r,s,bound):
    # Enumerate ordinary integer partitions, grouping equal sizes together.
    # For each such partition take its product of decoration counts.
    out = [0]*(bound+1)
    def visit(weight, low, ways):
        out[weight] += ways
        for v in range(low, bound-weight+1):
            colors = s if v%2 else r
            for t in range(1,(bound-weight)//v + 1):
                visit(weight+v*t,v+1,ways*decorations(t,colors))
    visit(0,1,1)
    return out


def tuples(r,s,k,bound):
    one = components(r,s,bound)
    out = [1]+[0]*bound
    for _ in range(k):
        out = [sum(out[i]*one[n-i] for i in range(n+1)) for n in range(bound+1)]
    return out


def arithmetic(r,s,k,bound):
    # (1.2) as a signed Euler product, then multiply qB'/B by B over Z.
    # No division in a finite field. All divisions by n are exact in Z.
    exps = {1:-2*s*k, 2:(3*s-2*r)*k, 4:-(s-r)*k}
    kernel = [0]*(bound+1)
    for d,e in exps.items():
        for v in range(d,bound+1,d):
            for j in range(v,bound+1,v):
                kernel[j] -= e*v
    b = [1]
    for n in range(1,bound+1):
        q,rem = divmod(sum(b[n-i]*kernel[i] for i in range(1,n+1)),n)
        require(rem==0 and q>0, 'integer recurrence',r,s,k,n,q,rem)
        b.append(q)
    return b


def main():
    example = [obj for w,obj in objects(1,2,1,2) if w==2]
    require(len(example)==10 and len(set(example))==10,'source example')
    print('Example (1,2,1), degree 2. Each entry is (size,component,color,overline).')
    for obj in example: print(obj)
    print(f'All degrees from 0. Literal through {LITERAL}, partitions through {PARTITIONS}, arithmetic through {EXACT}.')
    with (HERE/'prefix.txt').open('w') as f, (HERE/'small.csv').open('w') as g:
        print('r,s,k,degree,integer_count',file=g)
        total = 0
        for params,offsets in CASES.items():
            raw = Counter(w for w,_ in objects(*params,LITERAL))
            c = tuples(*params,PARTITIONS)
            b = arithmetic(*params,EXACT)
            require([raw[i] for i in range(LITERAL+1)]==c[:LITERAL+1],params,'literal')
            require(c==b[:PARTITIONS+1],params,'partitions')
            for i,v in enumerate(c):
                print(*params,i,v,sep=',',file=g)
            digits = ''.join(str(v%5) for v in b)
            print(*params,digits,file=f)
            print(params, 'literal', c[:LITERAL+1], 'prefix-sha256',sha256(digits.encode()).hexdigest())
            for o in offsets:
                where = range(o,len(b),25)
                bad = [(i,b[i]%5) for i in where if b[i]%5]
                require(not bad,params,o,bad[:5])
                total += len(where)
                print('  offset',o, 'checks',len(where),'b(offset)',b[o],
                      'b(25+offset)',b[o+25], 'first residue mod 25',b[o]%25)
    print('Integer progression tests',total,'failures 0')

if __name__=='__main__':
    main()
