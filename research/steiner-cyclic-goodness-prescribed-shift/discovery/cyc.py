import sys
sys.path.insert(0,'base/discovery')
from hunt import *
def run(r,h):
 t=2*P+h;v=18*t+r;H=v//2;k=(5*v+19)//18-1
 best=12
 for rad in [1,2,3,5]:
  for e in [0,-1,1,-2]:
   s=t+e;N=H-2*s
   for near in [0,1]:
    D=Counter(range(s+1,N+1));del D[v//3]
    if near:D[s]+=1;del D[s+1]
    A=sum((i if i>=k else -i)*m for i,m in D.items())
    B=sum((2 if i>=k else -1)*m for i,m in D.items())//3
    hh=[]
    lo=min(D)
    if B==1:
     if A%2:continue
     y=A//2
     if y<k or y+lo>N:continue
     hh=[(lo,y,y+lo)]
    elif B==2:
     if A%2:continue
     y=A//4
     if y<k or y+lo+2>N:continue
     hh=[(lo,y-1,y-1+lo),(s+2,A//2-y+1,A//2-y+s+3)]
    else:continue
    for a in hh:D.subtract(a)
    if min(D.values())<0:continue
    F=D,k,hh,1,lo
    for config in configs():
     R=search(t,F,config,rad,best-1,500)
     if R is not None:
      print(r,h,rad,e,near,hh,config,R,flush=True)
      best=len(R[1])
      if best<=2:return
if __name__=='__main__':
 for r in [9,15]:
  for h in [0,1]:run(r,h)
