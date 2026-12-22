from more import *
import sympy as S
for name in ds:
 if name in json.load(open('best.json')) or name in json.load(open('low2.json')):continue
 d,V,H,D,r,n,k=inv(name)
 print(name)
 if name.startswith('L11a412'):
  for I in itertools.combinations(range(n),n-2):
   Z=S.Matrix(H.tolist());m=Z.extract(I,I).det()
   if m%3:print('unit',I,m,(-1)**k*m%3,'other',H.det()//9%3);break
 if name.startswith('L11n254'):
  for v in itertools.product(range(-2,3),repeat=n):
   if not any(v):continue
   x=M([v])
   if (x*V*x.transpose())[0,0]:continue
   T,U=M([(x*V).entries(),(x*V.transpose()).entries()]).transpose().hnf(transform=True)
   if T.tolist()[:2]==[[1,0],[0,1]]:
    print('found',v,U.tolist()[0]);break
