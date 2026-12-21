from large import positions,near
from run15 import *
from ordinary import cover
from math import gcd
def singles(v,s,lim=1000):
 t,r=divmod(v,18)
 k=(5*v+19)//18
 P=positions(t)
 def attempt(D,L,seed):
    F=v,sorted(D),[],[]
    if v//3 not in D:return
    ans=reduce(F,[(s,s%3)],lim,0,seed=seed)
    if not ans:return
    G,R=ans
    print(v,s,len(D),len(G[1]),flush=True)
    for i in range(1,max(2,(s+1)//2) if s%3==2 else 2):
      Z=solve(G,s,s%3,limit=1000000,allowed=R[0],short=[0,i] if s%3==2 else [0],plain=True)
      if Z:
       store('finite',(v,s),(L+G[3],Z));print('yes',v,s,flush=True);return True
 for seed in range(100):
    random.seed(seed)
    B=positions(t) if seed%2==0 else near(t)
    L=[];D=set(range(1,v//2+1))
    for a,b in B:
     if seed>1 and random.random()<.4:continue
     x,y=b-a,v//2-2*t+a;z=min(x+y,v-x-y)
     D.difference_update((x,y,z));L.append((x,y,z))
    if len(D)>37:
     A=1 if r==9 else 2;B=2 if r==9 else 4
     M=random.randrange(6)
     for j in range(2*t+1):
        a=row(j,t,t+A,3*t+B,M)
        if not set(a)<=D or v//3 in a or len(set(a))!=3:continue
        if min(j%(t/2),-j%(t/2))<=1+random.random():continue
        L.append(a);D.difference_update(a)
    if attempt(D,L,seed):return
if __name__=='__main__':singles(*map(int,sys.argv[1:]))
