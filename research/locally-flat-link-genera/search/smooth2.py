from smooth import *
def reduce0(L):
 path=[]
 while True:
  for i in range(L.size()):
   c=L.crossing(i)
   if L.r1(c):path.append([1,i]);break
   if L.r2(c):path.append([2,i]);break
  else:return path
def variants(L):
 for i in range(L.size()):
  for b in [0,1]:
   N=R.Link(L)
   if N.r3(N.crossing(i),b):yield [3,i,b],N
def expand(L):
 for i,j,b,h in itertools.product(range(L.size()),range(L.size()),range(2),range(2)):
  u=L.crossing(i).strand(b);v=L.crossing(j).strand(h)
  for a,c in itertools.product(range(2),repeat=2):
   if not L.r2(u,a,v,c,True,False):continue
   N=R.Link(L)
   assert N.r2(N.crossing(i).strand(b),a,N.crossing(j).strand(h),c)
   yield [5,i,b,a,j,h,c],N
def solve(L,g,depth=1,exp=0):
 seen=set()
 def rec(L,g,h,e):
  if L.size()==0:return [] if L.countComponents()==1 else None
  if L.countComponents()==1 and not g and L.size()<=10 and L.isAlternating():return None
  key=(L.brief(),g,h,e)
  if key in seen:return
  seen.add(key)
  def go(N,m,d=g,k=h,z=e):
   p=reduce0(N)
   a=rec(N,d,k,z)
   if a!=None:return [m]+p+a
  for i in range(L.size()):
   if L.countComponents()>1:
    N=R.Link(L);N.resolve(N.crossing(i))
    if N.countComponents()<L.countComponents():
     a=go(N,[0,i])
     if a!=None:return a
  if g:
   for i in range(L.size()):
    N=R.Link(L);N.change(N.crossing(i))
    a=go(N,[4,i],g-1)
    if a!=None:return a
  if h:
   for m,N in variants(L):
    a=go(N,m,g,h-1)
    if a!=None:return a
  if e and L.countComponents()>1:
   for m,N in expand(L):
    for i in range(L.size(),L.size()+2):
     M=R.Link(N);M.resolve(M.crossing(i))
     if M.countComponents()<N.countComponents():
      a=go(M,[0,i],g,h,e-1)
      if a!=None:return [m]+a
 return rec(L,g,depth,exp)
if __name__=='__main__':
 results=json.load(open('smooth.json'));lower=json.load(open('low2.json'))
 for name in ['L11a2{0}','L9a20{1}','L9a30{1}','L10a63{1}']+list(ds):
  if name in results or name not in lower or ds[name]['topological_four_genus']!='[0,1]':continue
  L=get(ds[name]);a=solve(L,1,2)
  if a==None:a=solve(L,1,0,1)
  print(name,a,flush=True)
  if a!=None:results[name]=a;json.dump(results,open('smooth2.json','w'))
