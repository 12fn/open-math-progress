from more import *
def improve():
 ans=upper.copy()
 for name in ds:
  if name in ans or name in lower:continue
  d,V,H,D,r,n,k=inv(name)
  if n>7:continue
  P=pair(V,k,2,40)
  if P is not None:
   print(name,d['smooth_four_genus'],k,flush=True)
   ans[name]=P.tolist()
   json.dump(ans,open('upper2.json','w'),default=int)
if __name__=='__main__':improve()
