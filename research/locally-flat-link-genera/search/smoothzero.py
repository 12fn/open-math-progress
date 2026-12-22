from reconstruct import *
from ribbon import det
def smooth(L,depth=2):
 r=L.countComponents()
 for d in range(depth+1):
  for op in options(L,d,2):
   M=apply(L,op)
   if r==3:
    a=smooth(M,depth-d if d>0 else min(depth,1))
    if a:return [[6]+op]+a
    continue
   K=R.Link(M);K.intelligentSimplify()
   if K.size()>10:continue
   if det(K) not in [1,9,25,49,81,121,169]:continue
   for N,p in paths(M,3):
    if N.size()==0:return [[6]+op]+p
    if N.size()>9:continue
    for bc in options(N,0,2,False):
     Z=apply(N,bc)
     if Z.linking():continue
     for T,q in paths(Z,2):
      if T.size()==0:return [[6]+op]+p+[[6]+bc]+q
if __name__=='__main__':
 for n,c in json.load(open('certificates.json')).items():
  if c['top']==0 and ds[n]['smooth_four_genus']=='[0,1]':
   print(n,flush=True)
   print(n,smooth(get(ds[n]),2 if ds[n]['components']==2 else 0),flush=True)
