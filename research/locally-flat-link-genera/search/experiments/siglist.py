from ribbon import *
for name in ['L11a192{0}','L11n118{1}']:
 L=get(ds[name]);seen=set()
 for d in range(3):
  for K,op in knots(L,d,3):
   D=det(K)
   if D!=math.isqrt(D)**2:continue
   K.intelligentSimplify()
   if K.size()>15 or K.knotSig() in seen:continue
   seen.add(K.knotSig())
   print(name,K.size(),D,K.knotSig(),op,K.brief(),flush=True)
