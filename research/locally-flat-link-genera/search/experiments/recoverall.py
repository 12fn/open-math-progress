from reconstruct import *
from ribbon import det
from movies import replay
from math import isqrt

def simple(L):
 T=R.Link(L);T.intelligentSimplify()
 if T.size():return
 for M,q in paths(L,5):
    if M.size()==0:return q
def oneknot(K,g,h):
 if not K.size():return []
 if g:
    for i in range(K.size()):
        M=R.Link(K);M.change(M.crossing(i))
        p=simple(M)
        if p!=None:return [[4,i]]+p
    for i in range(K.size()):
        M=R.Link(K);M.resolve(M.crossing(i));p=reduce0(M)
        a=solve(M,0,1)
        if a!=None:return [[0,i]]+p+a
 else:
    D=det(K)
    if D!=isqrt(D)**2:return
    if D==1:
        p=simple(R.Link(K))
        if p!=None:return p
    for dep in range(h+1):
     for op in options(K,dep,3,False):
        M=apply(K,op)
        if M.linking():continue
        p=simple(M)
        if p!=None:return [[6]+op]+p

def go(L,g,depth):
 seen=set()
 def rec(L,dep):
    if L.countComponents()==1:
        if L.size()>10 and g:return
        if L.size()>14:return
        if L.size() and L.knotSig() in seen:return
        if L.size():seen.add(L.knotSig())
        return oneknot(L,g,1 if depth<=1 else 0)
    pool=[]
    for d in range(dep+1):
        for op in options(L,d,3):
            N=apply(L,op);q=reduce0(N)
            pool.append((N.size(),d,op,q,N))
    for _,d,op,q,N in sorted(pool,key=lambda z:z[0]):
        if N.countComponents()>1 and N.size()>9:continue
        a=rec(N,dep-d)
        if a!=None:return [[6]+op]+q+a
 return rec(L,depth)
if __name__=='__main__':
 results=json.load(open('rest2.json'))
 for depth in [0,1,2]:
  for line in open('rest.log'):
    n,g=line.split();g=int(g)
    if n in results:continue
    d=ds[n];a=go(get(d),g,depth)
    if a:
        try:replay(d,dict(movie=a,top=g))
        except:print('invalid',n,a,flush=True);continue
        results[n]=a;json.dump(results,open('rest3.json','w'))
    print(n,g,depth,a!=None,flush=True)
