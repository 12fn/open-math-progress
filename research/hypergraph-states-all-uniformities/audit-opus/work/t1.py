from hg import *
import time
for k in [2,3]:
  for N in [6,10]:
    t=time.time(); s,_=sym_max(N,k,grid=200,dps=30); g=general_max_ALS(N,k,starts=10)
    print(k,N,mp.nstr(s,15),g,time.time()-t)
