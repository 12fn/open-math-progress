from more import *
from reconstruct import recover
A=json.load(open('allupper.json'))
B=json.load(open('low2.json'))
C=json.load(open('morepaths.json'))
C.update(json.load(open('smooth3.json')))
for line in open("supplement.log"):
 name,p=line.split(" ",1); C[name]=json.loads(p)
# two-band movies found by dual.py, then recovered with explicit R moves
C['L10a69{1}']=recover('L10a69{1}',[1,1,[[11,1,-1]],14,0],[1,-1,[],4,1])
C['L10a79{0}']=recover('L10a79{0}',[15,-1,[],16,1],[1,1,[],6,0])
cert={}
for name in ds:
 d,V,H,D,r,n,k=inv(name)
 h=(n-r+1-len(A[name]))//2
 typ=B.get(name,['sharp'])
 if name.startswith('L11a412'):typ=['double',3]
 if name.startswith('L11n247'):typ=['singular']
 if name in ['L11a192{0}','L11n118{1}','L10a69{1}','L10a79{0}']:
  typ=['cyclic',{50:5,72:3,90:3}[D],0]
 t=h if typ[0]!='cyclic' else (0 if name.startswith('L10') else None)
 cert[name]=dict(V=fs[name],basis=A[name],lower=typ,top=t,cyclic=h)
 if name in C and ((h==t and h>0 and isinstance(d['smooth_four_genus'],str)) or (typ[0]=='cyclic' and t==0) or name in ['L9a20{1}','L9a30{1}','L10a63{1}','L11a2{0}']):cert[name]['movie']=C[name]
json.dump(cert,open('certificates.json','w'),separators=(',',':'))
print(collections.Counter((a['lower'][0],a['top'],'movie' in a) for a in cert.values()))
