"""Find shifted leaf path orders. Independent verification is in verify.py."""
from math import gcd,prod
from functools import lru_cache
from pathlib import Path
from sys import argv

def make(m):
 ps=[p for p in range(2,m+1) if all(p%i for i in range(2,p)) and m%p]
 period=prod(ps)
 universe=(1<<period)-1
 masks={(p,i):universe//((1<<p)-1)<<i for p in ps for i in range(p)}
 def find(a):
  full=(1<<m)-1
  cop=[sum(1<<i for i in range(m) if gcd(a+i+1,v)==1) for v in range(1,m+1)]
  adj=[sum(1<<i for i in range(m) if gcd(a+i+1,a+v)==1) for v in range(1,m+1)]+[full]
  @lru_cache(maxsize=9000)
  def rec(mask,last):
   if not mask:return ()
   i=m-mask.bit_count()
   avail=mask&cop[i]&adj[last]
   while avail:
    b=avail & -avail
    x=b.bit_length()-1
    avail^=b
    rest=mask^b
    if rest and not rest&adj[x]&cop[i+1]:continue
    if rest and any((c&rest)==0 for c in cop[i+2:]):continue
    # Alternating parity when the remaining number of evens is tight.
    if ((rest&(0xAAAAAAAA if a%2==0 else 0x55555555)).bit_count()
        >(rest.bit_count()+((a+x+1)%2))//2):continue
    tail=rec(rest,x)
    if tail is not None:return (x+1,)+tail
  row=rec(full,m)
  rec.cache_clear()
  return row
 uncovered=universe
 results=[]
 while uncovered:
  r=(uncovered&-uncovered).bit_length()-1
  row=find(m*r)
  assert row,(m,r)
  bad=0
  for p in ps:
   for i,x in enumerate(row,1):
    if i%p==0 or (i<m and (row[i]-x)%p==0):
     bad |= masks[p,(-x*pow(m,-1,p))%p]
  assert not bad>>r&1
  uncovered &= bad
  results.append((row,universe^bad))
 # Remove redundant rows.
 uncovered=universe
 patterns=[]
 while uncovered:
  row,ok=max(results,key=lambda t:(t[1]&uncovered).bit_count())
  uncovered &= ~ok
  patterns.append(row)
 print(m,period,len(results),len(patterns),flush=True)
 Path('rows'+str(m)).write_text(''.join(' '.join(map(str,row))+'\n' for row in patterns))

for arg in argv[1:]:make(int(arg))
