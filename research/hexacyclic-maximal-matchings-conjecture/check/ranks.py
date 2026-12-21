#!/usr/bin/env python3
"""Independent checks of additional data for CONJECTURES.md.
Needs the tile enumerator from the other checker in this directory.
"""
from pathlib import Path
import sys
from functools import lru_cache
from itertools import product
from bounds import matrices, multiply, require, N

def orbit(w):
    return {v[i:]+v[:i] for v in (w,w.translate(str.maketrans('BC','CB')))
            for i in range(len(w))}

def evidence(lines):
    # Selected observed patterns only. No extrapolation in these checks.
    for h in range(5,14):
        start=(h-5)*16
        lo,hi=([set(line.split()[2:]) for line in lines[k:k+8]]
               for k in (start,start+8))
        for rank,suffix in enumerate(('BB','BC','BAB'),start=2):
            require(hi[rank]==orbit('A'*(h-len(suffix))+suffix),'upper evidence')
        if h>=8:
            require(hi[5]==orbit('A'*(h-5)+'BAAAC'),'sixth from above')
        if h>=12:
            require(hi[6]==orbit('A'*(h-7)+'BAAAAAB'),'seventh from above')
            require(hi[7]==orbit('A'*(h-6)+'BAAAAC'),'eighth from above')
        if h>=6:
            k=h//2
            for d in range(1,k+1):
                require(orbit('B'*(h-d)+'C'*d) in lo[1:k+1],'two-run block')
        if h>=8:
            require(lo[k+1]==orbit('A'+'B'*(h-1)),'after two runs')
            if k+2<8:
                require(lo[k+2]==orbit('B'*(h-3)+'CBC'),'four changes')

def main(root):
    m=matrices(root)
    @lru_cache(None)
    def M(w):
        if len(w)==1:
            return m[w]
        return multiply(M(w[:-1]),m[w[-1]])
    def trace(x,y):
        return sum(x[i][j]*y[j][i] for i in N for j in N)
    two=[]
    for h in range(5,41):
        values=[trace(M('B'*d),M('C'*(h-d))) for d in range(1,h//2+1)]
        require(len(set(values))==len(values),'tie among two-run values')
        order=sorted(range(1,h//2+1),key=lambda d:values[d-1])
        if h>=6:
            require(order[-1]==2,'last run')
        if h>=9:
            require(order[:2]==[1,3] and order[-2:]==[4,2],'two-run ends')
        if h>=10:
            require(order[2]==5,'third run')
        if h>=14:
            require(order[-3]==7,'third last run')
        if h>=16:
            require(order[:5]==[1,3,5,8,6],'first five runs')
        two.append(' '.join(map(str,[h]+values)))
    require(two==(root/'two-runs.txt').read_text().splitlines(),'incorrect two-run certificate')
    print('checked two-run words, lengths 5 through 40')
    data=[]
    for h in range(5,14):
        # Ignore later rotations, then restore the orbit as a set so that
        # periodic words contribute the correct number of distinct rotations.
        ranks={}
        for letters in product('ABC',repeat=h):
            w=''.join(letters)
            z=w+w
            if any(z[k:k+h]<w for k in range(1,h)):
                continue
            value=trace(M(w[:h//2]),M(w[h//2:]))
            ranks.setdefault(value,[]).append(w)
        ordered=sorted(ranks)
        for v in ordered[:8]+ordered[:-9:-1]:
            words=sorted({u[i:]+u[:i] for u in ranks[v] for i in range(h)})
            data.append(f'{h} {v} '+' '.join(words))
        print('checked eight ranks at each end, length',h)
    evidence(data)
    require(data==(root/'ranks.txt').read_text().splitlines(),'incorrect rank certificate')

if __name__=='__main__':
    main(Path(sys.argv[1] if len(sys.argv)>1 else 'certificates'))
