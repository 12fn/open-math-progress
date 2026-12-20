from synth import *
from pathlib import Path
import time
def tiny(p,m,f=20):
 Q=15<<(m-3)
 for k in range((Q+p-1)//p,Q//(p-3)+1):
  if not wide.spec(p,m,k,f):continue
  fn=f'wide/{p}_{m}_{k}_{f}.gz'
  for i in range(3):
   wide.cert.clear()
   val=wide.store(p,m,k,f)
   if val:
    print(p,m,k,val,flush=True);break
  else:print('miss',p,m,k,flush=True)
if __name__=='__main__':
 random.seed(94826)
 for m in [9,10,8]:
  for p in range(40,28,-1):
   tiny(p,m)
