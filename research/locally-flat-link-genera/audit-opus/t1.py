from load import rows
from ind import *
import ind,collections,json
C=json.load(open('../certificates.json'))
R=[r for r in rows() if r['name']!='Name']
st=collections.Counter();bad=[]
for r in R:
    if r['name'] not in C:continue
    p=PD(r);V=C[r['name']]['V']
    st['nsol',p.nsol]+=1
    f=lambda t:p.alex(t);g=lambda t:valex(V,t)
    st['alex',same_alex(f,g)]+=1
    H=sym(V);a,b,z=inertia(H)
    for col in(0,1):
        s,mu,nz,d=p.signature(col)
        for e in(1,-1):
            for ee in (1,-1):
              st['sig',col,e,ee,(e*(s+ee*mu))==a-b]+=1
        st['nulldet',(nz,d)==(z,abs(bdet(H)))]+=1
    st['info',(a-b,z,abs(bdet(H)))==(int(r['signature']),int(r['nullity']),int(r['determinant']))]+=1
print(st)
