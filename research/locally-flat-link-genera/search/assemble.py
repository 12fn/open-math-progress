from more import *
A=json.load(open('allupper.json'))
B=json.load(open('low2.json'))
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
json.dump(cert,open('certificates.json','w'),separators=(',',':'))
print(collections.Counter((a['lower'][0],a['top'],'movie' in a) for a in cert.values()))
