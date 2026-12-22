from recoverall import *
def cross(L,d):
 pool=[]
 for i in range(L.size()):
    M=R.Link(L);M.change(M.crossing(i));q=reduce0(M)
    if M.size()==0:continue
    for N,p in paths(M,2):
        if N.size()<=M.size():pool.append((N.size(),[[4,i]]+q+p,N))
 seen=set()
 for _,steps,N in sorted(pool,key=lambda x:x[0]):
    if not all(N.components()) or N.brief() in seen:continue
    seen.add(N.brief())
    if N.countComponents()==2 and N.linking()==0 and N.size()<=8:
        for j in range(N.size()):
            B=R.Link(N);B.change(B.crossing(j))
            z=simple(B)
            if z!=None:return steps+[[4,j]]+z
    a=go(N,0,d)
    if a:return steps+a
if __name__=='__main__':
 results=json.load(open('rest3.json'))
 for dep in [0,1]:
  for line in open('rest.log'):
    n,g=line.split()
    if n in results:continue
    d=ds[n];a=cross(get(d),dep)
    if a:
        try:replay(d,dict(movie=a,top=int(g)))
        except:print('invalid',n,a,flush=True);continue
        results[n]=a;json.dump(results,open('rest4.json','w'))
    print(n,dep,a!=None,flush=True)
