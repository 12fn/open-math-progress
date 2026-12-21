from tile import *
def configs(h,near):
 for A,B,M,U in [(1,2,2,0),(1,2,3,0),(1,2,5,0),(1,2,0,0),(0,3,2,0),(0,3,3,0),(1,3,2,0),(1,2,4,0),(0,3,5,0),(1,1,2,0),(2,2,2,-1),(1,3,3,0),(2,1,2,0),(1,2,1,0)]:
  for rad in [1,2]:
   F=build(9,h,near=near,A=A,B=B,M=M,U=U,rad=rad)
   yield (h,near,A,B,M,U,rad),F
def store(path,conf,Z):
 with open('discovery/'+path,'a') as f:print(repr((conf,Z)),file=f,flush=True)
def main(h,near,task):
 for conf,F in configs(h,near):
  if task==0:
   print(conf,len(F[1]),*(int(bool(opt(F,s,b,limit=60))) for s,b in [(3,0),(4,1),(5,2),(7,1),(8,2),(11,2)]),flush=True)
  elif task==1:
   for s,b in [(3,0),(4,1),(5,2),(7,1),(8,2)]:
    if not opt(F,s,b,limit=200):continue
    ans=reduce(F,[(s,b)],800,2)
    if not ans:continue
    G,Rs=ans
    T=tile(G,[(s,b)],4,500000,Rs)
    print(conf,s,b,len(G[1]),bool(T),flush=True)
    store('g9',conf,(G,Rs,s,b))
  elif task==2:
   for g in [[(3,0),(5,2)],[(3,0),(7,1)],[(3,0),(4,1)],[(3,0),(8,2)],[(4,1),(5,2)]]:
    if not all(opt(F,s,b,limit=100) for s,b in g):continue
    print(conf,g,flush=True)
    Z=go(F,g,4,lim=500000,rlim=1200,how=0)
    if Z:store('z9',conf,Z);return
if __name__=='__main__':main(*map(int,sys.argv[1:]))
