from small import *
def try1(t,s,seed):
 v=18*t+15;q=v//3;k=5*t+5
 rng=random.Random(seed)
 pool=set(range(1,v//2+1));L=[]
 if seed%3:
  for j in range(2*t+1):
   x,y,z=row(j,t,t+1,3*t+3,2)
   if z<k or q in (x,y,z) or len(set([x,y,z]))<3 or x==t+1 or x==y or x not in pool or y not in pool or z not in pool:continue
   if rng.random()<.6:
    L.append((x,y,z));pool.difference_update((x,y,z))
 if seed%4:
  for a,b in (positions if seed%2 else near)(t):
   x,y=b-a,v//2-2*t+a;z=min(x+y,v-x-y)
   if {x,y,z}<=pool and rng.random()<.4:
    L.append((x,y,z));pool.difference_update((x,y,z))
 F=v,sorted(pool),[],[]
 T=reduce(F,[(s,s%3)],1500,0,seed=seed)
 if not T:return
 G,Rs=T
 print(seed,len(pool),len(G[1]),flush=True)
 store('s15g',t,(L,G,Rs,s))
 for d in range(1,min(s//2+1,6)):
  R=solve(G,s,s%3,plain=True,allowed=Rs[0],limit=2000000,short=[0,d] if s%3==2 else [0],echo=True)
  if R:
   print('success',flush=True)
   store('s15win',t,(L+G[3],R,s));return True
  if s%3==1:break
if __name__=='__main__':
 t=int(sys.argv[1])
 for i in range(200):
  if try1(t,6*t+5 if t!=5 else 7,i):break
