from ast import literal_eval
import math
from flex import *
from run9 import store
def run(H,ne,lo,hi,lim):
 seen=set()
 for s0,b0 in [(3,0),(4,1),(5,2),(7,1),(8,2),(6,0)]:
  for ln in open('discovery/g9'):
   conf,(G,Rs,s,b)=literal_eval(ln)
   if conf[:2]!=(H,ne) or (s0,b0)!=(s,b):continue
   if tuple(G[1]) in seen:continue
   seen.add(tuple(G[1]))
   for s1 in range(lo,hi):
    if math.gcd(s1,s)>1:continue
    for b1 in range(s1%3,s1//2+1,3):
     g=[(s,b),(s1,b1)]
     if s>s1:g=g[::-1]
     r=opt(G,s1,b1)
     if not r:continue
     allowed=[Rs[0],r] if s<s1 else [r,Rs[0]]
     if not tile(G,[g[0]],4,lim,allowed[:1]):continue
     if not tile(G,[g[1]],4,lim,allowed[1:]):continue
     for j in range(3):
      Z=flex(G,g,4,lim,allowed=allowed,echo=False,radius=[3,6,8][j],holes=[[(i+(j if k else 0))%s2 for i in range(b2)] for k,(s2,b2) in enumerate(g)])
      if Z:
       print(conf,g,len(G[1]),'SUCCESS',flush=True);store('z9',conf,Z);return
     print(conf,g,len(G[1]),'fail',flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
