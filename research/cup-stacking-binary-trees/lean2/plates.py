from synth import *
import base
from kind import spec
def create(r,j,d):
 ls=spec(r,j,d)
 fn=Path(f'plates/p{r}_{j}_{d}.gz')
 if fn.exists():return True
 for i in range(70):
  mv=base.attempt(-1,ls,90)
  if mv:
   v=verify.play(7,-1,mv)
   assert sorted(ls)==sorted((n,7-verify.depth(i))for i,n in v.items())
   with gzip.open(fn,'wt') as f:json.dump(mv,f)
   return True
 return False
if __name__=='__main__':
 random.seed(712)
 for r in (7,9,11,13,5,6,4,8,10,12):
  k=r
  print(r,[int(create(r,j,0))for j in range(k+1)], [int(create(r,k//2,d))for d in (1,-1,2,-2)],flush=True)
