from flex import *
from run9 import store
def build15(h,rad=1,A=2,B=4,M=2,U=0,extra=None,md=0):
 t=600+h;a=t+1
 u=17*a//2-1-h
 if extra==None:extra=[1,t,8*a-1,9*a-2,u,u+1]
 return build(15,h,A=A,B=B,M=M,U=U,rad=rad,extra=extra)
def setups(h):
 for rad in [1,2]:
  for A,B,M,U in [(2,4,2,0),(2,4,3,0),(1,4,0,0),(1,4,5,0),(2,4,4,0),(1,4,1,0),(2,4,5,0),(1,4,2,0),(1,4,3,0),(1,4,4,0),(1,3,2,0),(2,3,2,0),(0,4,2,0),(0,5,3,0),(2,4,0,0),(2,4,1,0),(1,5,2,0),(2,3,3,0)]:
   yield (h,rad,A,B,M,U),build15(h,rad,A,B,M,U)
def test(h,s,b,seed):
 for c,F in setups(h):
  if not opt(F,s,b,False):continue
  r=opt(F,s,b,limit=500)
  print(c,'feas',bool(r),flush=True)
  if not r:continue
  ans=reduce(F,[(s,b)],1200,random.choice((0,2)),seed=seed)
  if not ans:continue
  G,Rs=ans
  T=tile(G,[(s,b)],12,1500000,Rs,echo=True)
  print('red',len(G[1]),flush=True)
  store('g15',c,(G,Rs,s,b))
  if T:store('ok15',c,(G,T,[(s,b)],12,{x:0 for x in G[1]},1))
  for p in [3,6]:
   P=opt(G,p,0)
   if not P:continue
   if tile(G,[(p,0)],12,500000,[P],echo=True):
    Z=flex(G,[(p,0),(s,b)],12,500000,[P,Rs[0]],echo=True)
    if Z:store('z15',c,Z);return
if __name__=='__main__':test(*map(int,sys.argv[1:]))
