from dual import *
import sympy as S
from flint import fmpz_mat as M
def fox(L,q):
 s,N=raw(L);p={b:a for a,b in N.items()}
 def arc(j):
  while j%2:j=p[j]
  return j//2
 mat=M(len(s),len(s))
 rows=[]
 for j,sg in enumerate(s):
  a=arc(p[2*j]);b=arc(2*j+1)
  mat[j,j]+=1;mat[j,a]+=1;mat[j,b]-=2
  rows.append((j,a,b,sg))
 B=mat.inv() if False else M([row[1:] for row in mat.tolist()[1:]])
 v=[0]+[int(i*B.det())%q for i in B.inv().transpose().tolist()[0]]
 return v,rows
t=S.symbols('t')
def calc(L,q):
 v,rows=fox(L,q);print(v)
 # 2x2 representation x--> [[0,z^k*t],[z^-k,0]], square=t
 # use z^2+z+...=0
 from flint import fmpz_poly as P
 mod=P([1]*q)
 # z encoded y, evaluate at t=integer. row relation b a - j b when +, b j - a b otherwise
 def ev(x):
  A=[[P() for _ in range(2*len(v))] for _ in range(2*len(v))]
  for i,a,b,s in rows:
   j=i
   if s==-1:j,a=a,j
   for l in range(2):
    A[2*i+l][2*b+l]+=1
    A[2*i+l][2*j+l]-=1
    for c,d,o in [(a,b,1),(b,j,-1)]:
     A[2*i+l][2*c+1-l]+=P([0]*((v[d]*(1-2*l))%q)+[o*(x if l==0 else 1)])
  A=[r[2:] for r in A[2:]]
  ans=P([1])
  while A:
   if not any(a[0]%mod for a in A):return P()
   i=next(i for i,r in enumerate(A) if r[0]%mod)
   if i:ans=-ans;A[0],A[i]=A[i],A[0]
   r=A[0]
   import flint
   g,a,_=flint.fmpq_poly(r[0]).xgcd(flint.fmpq_poly(mod))
   assert g==1
   ans=ans*r[0]%mod
   A=[[(u-a*row[0]*w)%mod for u,w in zip(row[1:],r[1:])] for row in A[1:]]
  return ans
 l=[ev(i) for i in range(1,2*len(v)+2)]
 print([str(z) for z in l[:3]])
 print([S.factor(S.interpolate([(i+1,int(z[j])) for i,z in enumerate(l)],t)/(1-t)) for j in range(q-1)])
for name,q in [('L11a192{0}',5),('L11n118{1}',3)]:calc(get(ds[name]),q)
