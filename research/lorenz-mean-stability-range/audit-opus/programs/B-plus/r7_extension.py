"""Referee r7 (ranges (f), (g), (h)): more cells, same prover as r3, plus end-to-end exact points as in r4."""
from r3_sturm import *
from r4_points import verify
import random
ra=lambda B:-(F(3,4)+F(1,10)*B); rb=lambda B:-(1+F(2,25)*B)
ext={'X2':((F(6),F(10)),(F(0),F(7)),F(1,2),F(0),ra),
'X3':((F(10),F(20)),(F(0),F(5)),F(1,2),F(0),ra),'X4':((F(20),F(40)),(F(0),F(4)),F(1,2),F(0),rb)}
if __name__=='__main__':
    random.seed(7)
    for nm,sp in ext.items():
        t0=time.time(); r,inf=cell(nm,sp); print(nm,'PROVED' if r else 'NOT PROVED',inf,'%.0fs'%(time.time()-t0),flush=True)
        if r:
            for _ in range(40):
                (lo,hi),(ml,mh),a,c,rho=sp; B=random.choice([lo,hi,lo+(hi-lo)*F(random.randint(1,99),100)]); m=mh*random.choice([F(1),F(random.randint(1,999),1000)]); s=(B+1)*(1+m); rH=s*(s+B+3)/(s-B-1)
                assert verify(B,s,1+(rH-1)*random.choice([F(1),F(random.randint(1,999),1000),F(1,10**6)]),a,c,rho) is True
            print('   40 end-to-end points exact')
