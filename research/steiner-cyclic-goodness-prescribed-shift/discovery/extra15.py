from com15 import *
def hunt(s):
 done=set()
 for j in range(500):
  for rad in [1,2]:
   v,mid=data0(0,rad)
   Es=list(opts(601))
   random.shuffle(Es)
   if j==0:Es=[[1,600,4806,4807,4808,5407]]+Es
   for E in Es:
    if any(5000<x<5300 for x in E):continue
    T=mine((v,sorted(mid+E)),[(s,s%3)],200,j*100+random.randint(0,100))
    if not T:continue
    G,R=T
    if str(R) in done:continue
    done.add(str(R))
    print(E,len(G[1]),flush=True)
    for i in range(1,4):
     Z=tile(G,[(s,s%3)],6,500000,R,holes=[[0,i] if s%3==2 else [0]],echo=True)
     if Z:
      store('more'+str(s),E,(G,Z,[(s,s%3)],6,{x:0 for x in G[1]},1))
      print('found',G[1],flush=True)
      break
    if Z and E==[1,600,4806,4807,4808,5407]:return
if __name__=='__main__':hunt(int(sys.argv[1]))
