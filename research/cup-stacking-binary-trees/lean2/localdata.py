"""Additional direct witnesses stored under local/."""
import stretch, explore
from explore import *
def choices(path):
 yield path
 yield Path('local') / path.relative_to(verify.here)
def locate(*s):
 for p in choices(verify.here.joinpath(*s)):
  if p.exists():return p
@lru_cache(None)
def wide(p,m):
 d=explore.wide(p,m).copy()
 if p<=40:
  for f in sorted(Path('local/wide').glob(f'{p}_{m}_*_20.gz')):
   v=verify.check(verify.read(f),p,m,-1)
   d[sum(v.values())]=tuple(v.get(i,0) for i in range(4))
 return d
@lru_cache(None)
def pop(w,m,t):
 f=locate(f'bank/{w}_{m}_{t}.gz')
 if f:return Counter({w-i:n for i,n in verify.check(verify.read(f),w,m,t).items()})
su.file_pop=pop
pt.wide=wide
stretch.wide=wide
import row_gen
row_gen.wide=wide
if __name__=='__main__':
 for L in range(15,22):
  print(L,[(i,sorted(wide(2*L,i)),sorted(wide(2*L-1,i)))for i in (8,9)],[(bool(su.upper(L,z)),bool(pop(L+8,7,z+1))) for z in (1,-1)],bool(su.cap(L,0)))
