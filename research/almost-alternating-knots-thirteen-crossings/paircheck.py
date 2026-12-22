"""Check the bibliographic crosswalk using only pairs.log and the original table.
The isometry check is numerical and supplementary. It never proves a new row."""
import json,sys,collections,csv
import regina as R,snappy
from verify import require
def test(k,p,orig):
    require(sorted(map(abs,p))==list(range(2,27,2)) and sum(i<0 for i in p)==1,'DT data')
    L=R.Link.fromDT(p)
    j=L.jones()
    w=R.Laurent(j);w.invertX()
    require(R.Link.fromPD(orig).jones() in (j,w),'Jones mismatch')
    require(not L.isAlternating(),'unexpected alternating')
    good=0
    for i in range(13):
        L.change(L.crossing(i))
        good+=L.isAlternating()
        L.change(L.crossing(i))
    require(good==1,'switch')
    A=snappy.Manifold('DT:'+str(p))
    B=snappy.Link(orig).exterior()
    require(any(f.extends_to_link() for f in A.is_isometric_to(B,return_isometries=True)),'no agreement')
if __name__=='__main__':
    D=json.load(open('rows.json'))
    T={r['name']:r['AA'] for r in csv.DictReader(open('results.tsv'),delimiter='\t')}
    seen=set();names=set()
    for l in open('pairs.log'):
        if l.startswith('#'):continue
        k,*a=l.split()
        p=list(map(int,a))
        require(tuple(p) not in seen and T[k]=='yes','duplicate or discrepancy')
        test(k,p,D[k][2])
        seen.add(tuple(p));names.add(k)
    require((len(seen),len(names))==(159,80),'counts')
    try:test('13n_1',p,D['13n_1'][2])
    except ValueError as e:print('rejected false pair',e)
    else:raise ValueError('failed negative test')
    print(len(seen),len(names))
