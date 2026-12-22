from reconstruct import *
from smooth3 import band
def go(L):
 for depth in range(3):
  for i in range(L.size()):
   M=R.Link(L);M.resolve(M.crossing(i))
   if M.countComponents()!=2:continue
   p=reduce0(M)
   for op in options(M,depth,2):
    N=apply(M,op);q=reduce0(N)
    T=R.Link(N);T.intelligentSimplify()
    if T.size()>9:continue
    a=band(N,1,2,0,1)
    if a!=None:return [[0,i]]+p+[[6]+op]+q+a
if __name__=='__main__':
 for n in ['L11a387{1,0}','L11a387{0,1}','L11a387{1,1}','L11a452{0,1}']:
  print(n,go(get(ds[n])),flush=True)
