from patch import *
import json
def low(v,D):
 p=5;k=(5*v+19)//18-1
 F=(v,D)
 opts=[(x,y,z) for j,x in enumerate(D) for y in D[j:] if max(y,k)<=(z:=min(x+y,v-x-y)) and z in D and 3*x!=v]
 for i in [1,2]:
  A=solve(F,5,2,allowed=opts,plain=True,short=[0,i],limit=500000,echo=True)
  if A:
   print(len(A),D,A,flush=True)
   return A
if __name__=='__main__':
 D=json.load(open('cert/fifteen_join.json'))['base'][0]
 low(10815,D)
 s,L,W=json.load(open('cert/small15.json'))['105,35']
 low(105,sorted(set(range(1,53))-set(d for a in L for d in a)))
