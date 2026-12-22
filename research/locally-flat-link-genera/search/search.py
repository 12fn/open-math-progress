from form import *
import math,functools
@functools.cache
def vecs(n,b):
 return [M([v]) for v in sorted(itertools.product(range(-b,b+1),repeat=n),key=lambda v:sum(t*t for t in v)) if next((i for i in v if i),0)>0 and math.gcd(*v)==1]
def pair(V,k,b=1,limit=100):
 n=V.nrows();T=V.transpose()
 for x in vecs(n,b):
  a=x*V
  if (a*x.transpose())[0,0]:continue
  c=x*T
  H,U=M([a.entries(),c.entries()]).transpose().hnf(transform=True)
  for j in (0,1):
   if H[j,0]!=1-j or H[j,1]!=j:continue
   y=M([U.tolist()[j]])
   P=M([x.entries(),y.entries()])
   if k==1:return P
   if limit<=0:return None
   limit-=1
   B=M(U.tolist()[H.rank():]).lll()
   # quotient by x (primitive)
   C=M([x.entries()]+B.tolist()).transpose()
   # drop one row when redundant using kernel relation
   rel=C.transpose().hnf(transform=True)[1].tolist()[-1][1:]
   assert math.gcd(*map(int,rel))==1
   U=M([rel]).transpose().hnf(transform=True)[1].inv(integer=True).transpose()
   B=M(U.tolist()[1:])*B
   W=B*V*B.transpose()
   if W.nrows()<2*(k-1):break
   Z=pair(W,k-1,b,20)
   if Z is not None:return M(P.tolist()+(Z*B).tolist())
   break

if __name__=='__main__':
 import sys
 ds=json.load(open('selected.json'))
 fs=json.load(open('forms.json'))
 ans={}
 for d in ds:
  name=d['name'];V=M(fs[name]);k=(V.nrows()+1-d['components'])//2-json.loads(d['topological_four_genus'])[0]
  if V.nrows()==2*k+1 and k>1:
   # direct hyperplane
   P=None
   for x in vecs(V.nrows(),1):
    H,U=x.transpose().hnf(transform=True)
    B=M(U.tolist()[1:]);W=B*V*B.transpose()
    if all((W*t-W.transpose()).det()==t**k for t in range(-1,k+2)):
     P=B;break
  else:P=pair(V,k,1,25)
  if P is not None:
   W=P*V*P.transpose()
   assert all((W*t-W.transpose()).det()==t**k for t in range(-k,k+1))
   print(name,d['smooth_four_genus'],k,flush=True)
   ans[name]=P.tolist()
 json.dump(ans,open('upper.json','w'),default=int)
