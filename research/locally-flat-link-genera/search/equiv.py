from form import *
from check import annulus9,minor4
import math
def reductions(A):
 T=A.transpose();n=A.nrows()
 for t,V in enumerate([A,T]):
  U,F=V.hnf(transform=True)
  for x in F.tolist()[V.rank():]:
   w=V
   h,P=(w*M([x]).transpose()).hnf(transform=True)
   if h[0,0]!=1:continue
   K=M(P.tolist()[1:]);z=(M([x])*P.inv(integer=True)).tolist()[0][1:]
   U=M([z]).transpose().hnf(transform=True)[1].inv(integer=True).transpose()
   R=M([P.tolist()[0],x]+(M(U.tolist()[1:])*K).tolist())
   assert abs(R.det())==1
   B=R*A*R.transpose()
   yield R,M([r[2:] for r in B.tolist()[2:]])
def reduce(A):
 L=[]
 while True:
  a=next(reductions(A),None)
  if a==None:return A,L
  U,A=a;L.append(U.tolist())
if __name__=='__main__':
 cnt=collections.Counter();fs=json.load(open('forms.json'))
 for d in json.load(open('selected.json')):
  n=d['name']
  V,u=reduce(M(fs[n]));W,v=reduce(M(field(d,'seifert_matrix')))
  cnt[V.nrows(),W.nrows(),V.det()==0]+=1
  if n in annulus9 or n in minor4:print(n,V.nrows(),W.nrows(),V.det())
 print(cnt)
