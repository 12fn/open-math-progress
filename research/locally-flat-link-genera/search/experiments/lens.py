from recoverall import *
ns=['L10a44{0}','L10a46{0}']
def pool(L,dmax):
 seen=set()
 for d in range(dmax+1):
  for op in options(L,d,3):
    K=apply(L,op)
    K.intelligentSimplify()
    if K.size()>11:continue
    sig=K.knotSig()
    if sig in seen:continue
    seen.add(sig)
    yield K,op
if __name__=='__main__':
 for n in ns:
  for K,op in pool(get(ds[n]),2):
    print(n,K.size(),det(K),K.knotSig(),op,flush=True)
