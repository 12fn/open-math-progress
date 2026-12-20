"""Small, exhaustive collision tests of the lifting statements in §§20,22.
Vary the entire string of bit cutoffs including the padded cases.
"""
from collections import Counter
from itertools import combinations_with_replacement

def check():
    prefix=full=mixed=0
    for b in range(1,9):
        mod=1<<b
        for j in range(7):
            J=1<<j
            for seq in combinations_with_replacement(range(b+1),j):
                ds=seq[::-1]+(0,)*5
                # For an endpoint, a midpoint, or an omitted digit,
                # the m-dependent part is m rounded down at its cutoff.
                # Arbitrary record-dependent additive constants, including
                # half-integer type and rho, do not change collisions.
                values=[sum((m>>d)<<(d+i) for i,d in enumerate(ds[:j]))-J*m
                        for m in range(mod)]
                for s in {1,b//2+1,b+1}:
                    q=1+(1<<s)
                    # §20. A full record can use the modulus t. If the
                    # first digit was omitted, use only b bits.
                    assert len({(q*m+v)%(mod<<s) for m,v in enumerate(values)})==mod
                    full+=1
                    if ds[0]==b:
                        assert len({(q*m+v)%mod for m,v in enumerate(values)})==mod
                        prefix+=1
                    # §22. Check the bound before rounding the bit loss
                    # up to 14+2R. Every possible value of the RHS counts.
                    for h,p in ((2,3),(3,7),(4,5),(4,7)):
                        q=p+(1<<s)
                        loss=min(h,ds[h])+min(h+s,ds[h-1]-ds[h])
                        loss+=sum(min(v,ds[v-1]-ds[v]) for v in range(1,h))
                        if loss<b:
                            cans=Counter((((q<<h)*m+p*v)%mod)
                                         for m,v in enumerate(values))
                            assert max(cans.values())<=1<<loss,(b,j,h,p,s,seq)
                            mixed+=1
    print('Lift tests, complete records',full,'omitted prefixes',prefix,'mixed nontrivial bounds',mixed)
if __name__=='__main__':check()
