"""Optional rational certificate search for the rational squared optima."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import json
import sys
from kernels import null, red
from gram import gram, psd
from search import run
from groups import transport

def recover(N,u):
    H,v,L=gram(N,u)
    if psd(H): return H
    C=run(N,u,600)
    # One variable per within-block off-diagonal entry. Impose polynomial
    # matching, then the numerical nullspace reconstructed over Q.
    pairs=sum(L,[])
    eq=[[Q(int(p in group)) for p in pairs]+[sum(H[i][j] for i,j in group)]
        for group in L]
    for o in (0,8):
        for vec in null([r[o:o+8] for r in C[o:o+8]]):
            w=[Q(0)]*16
            w[o:o+8]=[Q(x).limit_denominator(100) for x in vec]
            for k in range(o,o+8):
                eq.append([w[i^j^k] if k in (i,j) else Q(0) for i,j in pairs]+[(1-u)*w[k]])
    R,piv=red(eq,0)
    assert max(piv)<len(pairs)
    for denom in [1,2,3,4,5,6,8,9,10,12,16,24,32,64,100,256,1000]:
        w=[Q(round(C[i][j]*denom),denom) for i,j in pairs]
        for r,p in zip(R,piv):
            w[p]=r[-1]-sum(x*y for x,y in zip(w,r) if y)+w[p]
        for (i,j),a in zip(pairs,w):
            H[i][j]=H[j][i]=a
        if psd(H):
            return H
    raise ValueError(N)

def pack(G):
    d=lcm(*(Q(a).denominator for r in G for a in r))
    return [d,[[int(x*d) for x in r[8*(i//8):8*(i//8)+8]] for i,r in enumerate(G)]]

if __name__=='__main__':
    result={}
    for N,u in [(27,3),(300,4),(301,Q(25,9)),(857,2),(25,3),(3,Q(25,9)),(23,5),(60,2),(15,2),(831,4),(854,4),(6014,8)]:
        G=recover(N,u)
        result[N]=pack(G)
        print(N,result[N][0])
    if sys.argv[1:]==['--check']:
        assert json.loads(Path('grams.json').read_text())=={str(n):r for n,r in result.items()}
        lines=['seed row p a k c']
        for _,_,families in json.loads(Path('table.json').read_text()):
            for seed,rows in families.items():
                for n in rows:
                    if int(seed)!=n:
                        args=transport(int(seed),n)
                        lines.append(' '.join(map(str,[seed,n,*args])))
        assert lines==Path('maps.txt').read_text().splitlines()
        print("Reproduced all Gram matrices and maps.")
        sys.exit(0)
    if sys.argv[1:]:
        sys.exit('usage: python -B generate.py [--check]')
    with open('grams.json','w') as f:
        for i,(k,(d,a)) in enumerate(result.items()):
            print('{' if not i else ',',json.dumps(str(k)),': [',d,', [',file=f)
            print(',\n'.join('  '+json.dumps(r) for r in a)+']]',end='',file=f)
        print('}',file=f)
