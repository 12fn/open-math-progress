import sys
sys.path[:0]=['../grind3','../grind3/search']
import verify
from collections import Counter
import packtest as pt, supplies as su
from functools import lru_cache
from pathlib import Path
@lru_cache(None)
def wide(p,m):
 d={}
 for f in sorted(Path('../grind3/wide').glob(f'{p}_{m}_*_20.gz')):
  v=verify.check(verify.read(f),p,m,-1)
  d[sum(v.values())]=tuple(v.get(i,0)for i in range(4))
 return d
pt.wide=wide
@lru_cache(None)
def pop(w,m,t):
 f=Path(f'../grind3/bank/{w}_{m}_{t}.gz')
 if f.exists():return Counter({w-i:n for i,n in verify.check(verify.read(f),w,m,t).items()})
su.file_pop=pop
