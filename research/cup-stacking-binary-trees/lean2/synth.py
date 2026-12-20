"""Optional rediscovery of supplementary certificates. Run from lean2.
The build only requires the saved certificates. No dependency on the
search routine occurs in any theorem."""
from pathlib import Path
import os, sys, pickle, signal, random, gzip, json
sys.path[:0]=[str(Path(p).resolve()) for p in ['../grind3','../grind3/search']]
class OnlyData(pickle.Unpickler):
 def find_class(self,m,n): raise ValueError((m,n))
def load(f):return OnlyData(f).load()
pickle.load=load
import verify
import zgen
import wide
import batch
os.chdir('local')
def donor(w,m=12):
 q=15<<(m-3); n=round(q/(w-1.5))
 for f in (5,6,7,8,9,10,12,15):
  wide.cert.clear()
  a=wide.spec(w,m,n,f)
  if a:
   print('trying',w,m,f,a[0],flush=True)
   if wide.store(w,m,n,f):return
 raise ValueError(w)
def upper(L):
 for t in range(3,L+1):
  for m in range(7,12):
   signal.alarm(7)
   try:
    if zgen.build(L+1,t,m):
     print('got',L,t,m,flush=True);break
   except TimeoutError:pass
   finally:signal.alarm(0)
  else:print('missing',L,t,flush=True)
if __name__=='__main__':
 random.seed(6176)
 for x in sys.argv[1:]:
  if int(x)<50:upper(int(x))
  else:donor(int(x))
