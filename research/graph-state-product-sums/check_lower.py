"""Standalone finite premises for the class 586 lower bound. See proof.md for inference."""
from itertools import product, combinations
from pathlib import Path
import sys

def require(ok,error):
    if not ok:raise ValueError(error)

def verify(src):
    edges='06 14 35 78 16 27 48 01 23 58 67 02 37 45 68'.split()
    f={z:(-1)**sum(z[int(a)]*z[int(b)] for a,b in edges)
       for z in product([0,1],repeat=9)}
    words=[]
    for row in src.splitlines():
        cut,e,w=row.split()
        require(len(w)==9 and set(w)<=set('IXYZ') and w.count('I')==5,'weight')
        require(int(e) in (-1,1),'bad sign')
        require(len(cut)==len(set(cut))==4 and set(cut)<=set('012345678'),'bad cut')
        A=list(map(int,cut))
        require(all(w[i]=='I' for i in A),'support')
        # Check P|G> = e|G> by mapping each input ket to its unique output.
        # Exponents refer to i^exponent. Y|0> = i|1>, Y|1> = -i|0>.
        rows={a:[] for a in product([0,1],repeat=4)}
        for z,amp in f.items():
            y=tuple(1-b if c in 'XY' else b for b,c in zip(z,w))
            exponent=sum((1+2*b if c=='Y' else 2*b if c=='Z' else 0)
                         for b,c in zip(z,w))%4
            require(exponent%2==0 and (-1)**(exponent//2)*amp==int(e)*f[y],
                    'wrong eigenvalue')
            rows[tuple(z[i] for i in A)].append(amp)
        # For each fixed A the remaining bits run through the same lexicographic order.
        require(all(len(v)==32 for v in rows.values()),'row length')
        for v,u in combinations(rows.values(),2):
            require(sum(a*b for a,b in zip(v,u))==0,'cut rank')
        words.append(w)
    require(len(words)==5,'number of checks')
    for x,y in combinations(words,2):
        require(any(a!=b and 'I' not in (a,b) for a,b in zip(x,y)),'no conflict')
    return '586: five weight-four eigenoperators with rank-16 cuts, all pairs conflict'

if __name__=='__main__':
    print(verify(Path(sys.argv[1] if len(sys.argv)>1 else 'certificates/lower586.txt').read_text()))
