from check import *
C=json.load(open('certificates.json'));D=json.load(open('selected.json'))
for d in D:
 c=C[d['name']]
 if d['name'] in annulus9:
  B=c['basis']; print(d['name'],len(B)//2,[(-1)**i*det([r[:i]+r[i+1:] for r in B]) for i in range(len(B)+1)])
 if d['name'] in minor4:
  H=sym(c['V']);_,p,i=c['lower']
  print(d['name'],len(H),p,i+1,det(sub(H,[k for k in range(len(H)) if k!=i])))
