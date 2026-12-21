"""Negative controls for the frozen certificates, all in memory."""
from copy import deepcopy
from check import (P, Q, ROOTS, check_map, gram, isolate, maps, psd,
                   read, stationary, verify, witness)

def rejects(fn,*args):
    try:
        fn(*args)
    except AssertionError:
        return
    raise AssertionError(('mutation not detected',fn.__name__,args[:2]))

def main():
    table=read('table.json')
    data=read('grams.json')
    changes=maps()
    verify(table,data,changes,verbose=False)
    ranks={3:6,15:4,23:7,25:6,27:5,60:2,300:7,301:4,831:6,854:6,857:1,6014:7}
    count=0
    for s,co,D in table:
        g=P(co)
        eps=Q(1,2*10**12)
        lo,hi=Q(s)-eps,Q(s)+eps
        rejects(isolate,g,hi+eps,hi+3*eps)
        for key in D:
            n=int(key)
            if n in ROOTS:
                # A shift changes the remainder even when all calculus data agree.
                rejects(stationary,n,g+1,lo,hi)
                continue
            t=-g[0]/g[1]
            rejects(witness,n,t+Q(1,10**30))
            if key not in data:continue
            d,G=data[key]
            assert gram(n,t,data[key])==(ranks[n],)*2
            rejects(gram,n,t,[d+1,G])
            for o in (0,8):
                for i in range(8):
                    for j in range(i,8):
                        H=deepcopy(G)
                        H[o+i][j]+=1
                        H[o+j][i]=H[o+i][j]
                        rejects(gram,n,t,[d,H])
                        count+=1
    for m,(n,p,a,k,b) in changes.items():
        rejects(check_map,n,m,p,a,k^1,b)
    # Perturb the two blocks together so coefficient sums still match.
    # For 857 the off-diagonals at (0,3) and (1,2) share one monomial.
    d,G=deepcopy(data['857'])
    G[0][1]+=1
    G[1][0]+=1
    G[8][1]-=1
    G[9][0]-=1
    rejects(gram,857,Q(2),[d,G])
    rejects(psd,[[0,1],[1,1]])
    rejects(psd,[[1,2],[2,1]])
    print('Rejected',count,'symmetric Gram entry edits, plus denominator, PSD,')
    print('witness, map, root-interval and polynomial mutations.')

if __name__=='__main__':
    main()
