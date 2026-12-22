from more import *
from sympy import *
for name in ['L11a192{0}','L11n118{1}','L10a69{1}','L10a79{0}']:
 d,V,H,D,r,n,k=inv(name)
 print(name,d['braid_notation'],d['pd_notation_vector'])
 W=Matrix(V.tolist());Z=Matrix(H.tolist())
 v=Matrix(symbols('a:g')[:n] if n<=6 else symbols('a:g'))
 m=(W-W.T).nullspace()[0]
 i=next(i for i,a in enumerate(m) if abs(a)==1)
 x=v[i];v[i]=x+(1-(v.T*m)[0])/m[i]
 print(v.T, factor((v.T*Z.adjugate()*v)[0]-(-1)**k))
 if D:print([int(a)%D for a in (Z.inv()*D).diagonal()],'sign',d['signature'])
