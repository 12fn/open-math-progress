from smooth2 import *
# allowable merges and crossing changes, splits once down to one component
def band(L,merges,depth=1,extras=0,cap=3):
 seen=set()
 def rec(L,m,h,e,b):
  r=L.countComponents()
  if L.size()==0:return [] if m>=0 else None
  key=(L.brief(),m,h,e,b)
  if key in seen:return
  seen.add(key)
  def go(N,ops,i=m,j=h,k=e,l=b):
   p=reduce0(N)
   a=rec(N,i,j,k,l)
   if a!=None:return ops+p+a
  if m>=r:
   for i in range(L.size()):
    N=R.Link(L);N.change(N.crossing(i))
    a=go(N,[[4,i]],m-1)
    if a!=None:return a
  def act(N,i,q,z):
   N.resolve(N.crossing(i))
   if N.countComponents()<r:
    if m==0:return
    return go(N,q+[[0,i]],m-1,h,z,b)
   elif (r==1 or m==0) and b>0:
    return go(N,q+[[0,i]],m,h,z,b-1)
  for i in range(L.size()):
   a=act(R.Link(L),i,[],e)
   if a!=None:return a
  if h:
   for op,N in variants(L):
    a=go(N,[op],m,h-1)
    if a!=None:return a
  if e:
   for op,N in expand(L):
    for i in range(L.size(),L.size()+2):
     a=act(R.Link(N),i,[op],e-1)
     if a!=None:return a
 return rec(L,merges,depth,extras,cap)
if __name__=='__main__':
 results=json.load(open('smooth2.json'))
 for name in ['L11a192{0}','L11n118{1}','L10a69{1}','L10a79{0}','L11a2{0}']:
  for h,e,b in [(1,0,3),(0,1,2),(2,1,2)]:
   a=band(get(ds[name]),1+(name=='L11a2{0}'),h,e,b)
   print(name,h,e,a,flush=True)
   if a!=None:results[name]=a;break
 json.dump(results,open('smooth3.json','w'))
