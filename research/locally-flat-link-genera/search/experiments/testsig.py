from more import *
for name in ds:
 d,V,H,D,r,n,k=inv(name)
 typ=json.load(open('low2.json')).get(name)
 if typ and typ[0]=='sig':
  t=typ[1];J=(V-V.transpose())*t
  R=M([a+b for a,b in zip(H.tolist(),J.tolist())]+[a+b for a,b in zip((-J).tolist(),H.tolist())])
  print(name,t,'null',2*n-R.rank(),d['signature'],d['smooth_four_genus'])
