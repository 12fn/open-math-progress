from more import *
from sympy import symbols,Matrix,factor
t=symbols('t')
for name in ds:
 if name in json.load(open('best.json')) or name in json.load(open('low2.json')):continue
 d,V,H,D,r,n,k=inv(name);W=Matrix(V.tolist())
 print(name,'snf',H.snf().entries()[::n+1],factor((W*t-W.T).det(method='domain-ge')),d['gauss_notation'])
 print('rad', (W-W.T).nullspace()[0].T, 'full rank mod', [(p,m) for p in [2,3,5,7,11,13] if (m:=max(sum(1 for x in (V*i-V.transpose()).snf().entries()[::n+1] if x%p==0) for i in range(1,p)))>n-2*k])
