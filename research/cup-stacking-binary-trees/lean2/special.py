"""Untrusted subset search for two-leaf plays on T_3."""
import sys
sys.path.insert(0,'../lean/gen')
from common import moves
def dist(i,j):
 n=0
 while i!=j:
  if i>j:i>>=1
  else:j>>=1
  n+=1
 return n
D={1<<i:{i+1:[]} for i in range(15)}
for mask in range(1,1<<15):
 if mask in D:continue
 res={}
 a=mask&(mask-1)
 while a:
  b=a^mask
  n=a.bit_count()
  if n<=6:
   for x,v in D[a].items():
    for y,u in D[b].items():
     if y not in res and dist(x,y)==n:res[y]=v+u+[(x,y)]
  a=mask&(a-1)
 D[mask]=res
def find(d):
 for a,r in D.items():
  if a.bit_count()!=d:continue
  for x,u in r.items():
   if x<8:continue
   for y,v in D[a^32767].items():
    if y>=8:return u+v
for d in range(4,9):
 mv=find(d)
 print(d,mv,flush=True)
 if mv:
  print(f'''  · simpa only [toPop_cons,toPop_nil,add_zero] using
      block_ok {moves(mv)} [(({15-d},0),1),(({d},0),1)] (by decide +kernel)
''')
