"""Independent local check of both pruning rules by enumerating signature slots.
Degree histograms saturate at the palette size. Zero neighbours is a separate bin.
"""
from itertools import product

def check(q,unknown):
    # One slot for every (own choice, exact set seen among last q colours).
    # DP considers every subset of slots and every feasible degree for each.
    dp={(0,)*(q+1):0}
    slots=0
    for own in range(q) if unknown else [-1]:
        for mask in range(1<<q):
            if unknown and mask & (1<<own):continue
            slots+=1
            seen=mask.bit_count()
            cost=q-int(unknown)-seen
            prev=dp.copy()
            for old,c in prev.items():
                for deg in (range(seen,q+1) if seen else [0]):
                    key=list(old)
                    key[deg]+=1
                    key=tuple(key)
                    dp[key]=min(dp.get(key,999),c+cost)
    for hist,minimum in dp.items():
        p=sum(hist[1:])
        z,t=hist[:2]
        h=int(hist[-1]>0)
        if q==3:
            if unknown:
                assert z<=3 and p<=9 and t<=6
                original=2*z+max(p-3,0)
                bound=2*z+max(t,p-3)
            else:
                assert z<=1 and p<=7 and p<=6+h and t<=3
                original=3*z+max(0,p-1)+max(0,p-4)
                bound=3*z+(p-h)+max(t,p-h-3)
        elif unknown:
            assert z<=2 and p<=2
            original=0
            bound=z
        else:
            assert z<=1 and p<=3 and t<=2
            original=0
            bound=2*z+max(t,p-1)
        assert original<=bound<=minimum
    print('free',q,'own unknown',unknown,'slots',slots,'feasible histograms',len(dp),'all bounds safe')
for q,r in product((2,3),(False,True)):check(q,r)
