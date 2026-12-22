from check import read,transfer
from fractions import Fraction as F
import json
def verify(claim,values):
    previous=F(4)
    assert len(claim)==9
    for i,k in enumerate(claim,1):
        l,u=values[i]
        a=l/values[i-1][1];b=u/values[i-1][0]
        assert b<previous
        assert F(k,10**12)<=a and b<F(k+1,10**12),(i+1,int(a*10**12),int(b*10**12))
        previous=a
    assert claim[6]>2862213752000
if __name__=='__main__':
    values=[(F(1),F(1))]
    for w in range(1,10):
        s='r'+str(w);rec=read(s,'json')
        assert rec[:3]==['S','U',w] and not rec[-1]
        assert rec[3]==[[0,1,i]for i in range(w+1)]
        assert sorted(rec[4])==sorted([[i,i,1]for i in range(w+1)]+[[i,i+1,0] for i in range(w)])
        a=[F(v,b) for v,b in transfer(rec,read(s,'vec'))]
        values.append((min(a),max(a)))
    claim=json.load(open('ratios.json'));verify(claim,values)
    print('ratio floors',claim)
    claim[6]-=1
    try:verify(claim,values)
    except AssertionError:print('rejected corrupted ratio')
    else:raise RuntimeError('mutation accepted')
