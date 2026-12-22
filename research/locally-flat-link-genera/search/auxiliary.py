from easy import *
from spherogram import Link
out={}
for n,V in json.load(open('certificates.json')).items():
 if n not in minor4.keys()|annulus9.keys():continue
 d=next(x for x in json.load(open('selected.json')) if x['name']==n)
 L=Link(field(d,'pd_notation_vector'))
 W=-M(L.seifert_matrix())
 for fn in [red,reduce]:
    X,U=fn(M(V['V']));Y,T=fn(W)
    r=find(X,Y,[1,2,3])
    if r:break
 print(n,W.nrows(),bool(r),flush=True)
 if r:out[n]=[W.tolist(),[U,T,*r]]
json.dump(out,open('auxiliary.json','w'),separators=(',',':'),default=int)
