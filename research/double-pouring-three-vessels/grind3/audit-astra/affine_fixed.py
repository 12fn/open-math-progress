"""Direct M-safety for individual points of the residual affine families.
The precomputed exclusions here are used only to select a concrete witness.
"""
from fixed import sufficient
from cases import *
from collections import Counter

def main(e):
    rng=Random(40392+e)
    spec=table('special'+('12' if e==12 else '')+'.txt')
    rows=[tuple(map(int,line.split())) for line in Path('bans%d'%e).read_text().splitlines()]
    totals=Counter()
    for Q,mu,A,B in spec:
        for offset in range(0,16,4):
            M=e+40+(mu-e)%4+offset
            U=1<<M
            n=A*U//(1024 if A==5446 else 4)+(B<<e)
            q=n>>e
            assert q%(5<<(e-2))==Q and 5*U<n and 5*n<28*U
            if any(q%h==0 for h in range(3,4096,2)):
                totals['small_divisor']+=1
                continue
            valid=[]
            for kind,a,p,d,c,*pairs in rows:
                if kind!=A:continue
                if any((n-U*b)%h==0 for h,b in zip(pairs[::2],pairs[1::2])):continue
                valid.append((1<<(M-e),q,a,p,d))
            assert valid,(e,Q,mu,A,B,M)
            test=triple(rng.choice(valid),e)
            assert sufficient(*test),test
            totals['fixed']+=1
            totals['slope%d'%A]+=1
    assert totals['small_divisor']+totals['fixed']==4*len(spec)
    print(e,dict(totals),flush=True)
if __name__=='__main__':
    main(11);main(12)
