from lens import *
def final(K):
 for i in range(K.size()):
    T=R.Link(K);T.change(T.crossing(i));q=reduce0(T)
    if not T.size():return [[4,i]]+q
    if det(T) in [1,9,25,49]:
        for N,p in paths(T,2):
            a=oneknot(N,0,0)
            if a!=None:return [[4,i]]+q+p+a
 for op in options(K,0,2,False):
    T=apply(K,op);q=reduce0(T)
    if T.size()==0:return [[6]+op]+q
    if T.size()>9 or not all(T.components()):continue
    for bc in options(T,0,2):
        M=apply(T,bc);a=simple(M)
        if a!=None:return [[6]+op]+q+[[6]+bc]+a
def find(n):
 seen=set();L=get(ds[n])
 pool=[]
 for l in open('lens.log'):
    name,s,D,sig,op=l.split(' ',4)
    if name!=n:continue
    op=json.loads(op)
    for K,q in paths(apply(L,op),4):
        if K.size()>11 or K.knotSig() in seen:continue
        seen.add(K.knotSig())
        pool.append((K.size(),K,[[6]+op]+q))
 for _,K,p in sorted(pool,key=lambda x:x[0]):
    print(n,_,p,flush=True)
    a=final(K)
    if a:
       try:replay(ds[n],dict(movie=p+a,top=1))
       except:continue
       return p+a
if __name__=='__main__':
 results=json.load(open('rest4.json'))
 for n in ns[::-1]:
    a=find(n);print('success',n,a,flush=True)
    if a:results[n]=a;json.dump(results,open('rest5.json','w'))
