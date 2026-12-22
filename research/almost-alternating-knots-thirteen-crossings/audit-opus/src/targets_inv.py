import json,regina as R,snappy
from own_moves import *
D=json.load(open('own_rows.json'))
for k in ('12n_370','12n_488'):
    p=json.loads(D[k]['pd_notation']);q=json.load(open(k+'.end.json'))
    A=R.Link.fromPD(p);B=R.Link.fromPD(q)
    print(k,'Jones equal',A.jones()==B.jones(),'HOMFLY equal',A.homflyAZ()==B.homflyAZ(),B.jones())
    M,N=[snappy.Link(x).exterior() for x in(p,q)]
    I=M.is_isometric_to(N,return_isometries=True)
    print('  isometries',len(I),'meridian-extending, orientation-preserving',sum(i.extends_to_link() and i.cusp_maps()[0].det()==1 for i in I),M.volume(),N.identify())
    print('  Kh thick? deltas (KnotInfo)',sorted({2*i-j for _,_,i,j in json.loads(D[k]['khovanov_unreduced_integral_vector'])}))
