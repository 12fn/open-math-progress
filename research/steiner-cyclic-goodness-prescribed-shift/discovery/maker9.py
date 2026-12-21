from ast import literal_eval
from ordinary import *
from tile import *
from run9 import store
def morph(d):
 i=(d+150)//300
 return (i*1203+3*(4*d-i*1201))//4
def tryfill(G):
 v,D,J,F=G
 new=list(map(morph,D))
 exc=[] if 4212 in new else [4212]
 for rad in [1,2,3]:
  res=remiddle(9,1,[4212],new+[4211],rad=rad,cap=3000)
  if res:return res
if __name__=='__main__':
 mode=int(sys.argv[1])
 if mode==0:
  c,(G,T,g,sc,maps,d)=literal_eval(open('discovery/z9').readlines()[2])
  print(tryfill(G),flush=True)
  for b in (1,3):
   for rad in [1,2,3,4]:
    res=epcase(b,[1000],[1001],rad,50000)
    if res:print(b,res,flush=True);break
 else:
  s=mode
  for ln in open('discovery/g9'):
   c,(G,Rs,t,b)=literal_eval(ln)
   if c[:2]!=(0,0):continue
   ans=minsol(G,s,s%3)
   if not ans:continue
   print(c,s,len(G[1]),flush=True)
   for k in [1,2,3,4]:
    T=tile(G,[(s,s%3)],4,3000000,[ans],echo=True,holes=[[0,k]])
    if T:
     print(G[1],flush=True)
     store('ok'+str(s),c,(G,T,[(s,2)],4,{x:0 for x in G[1]},1))
     res=tryfill(G)
     print('fill',res,flush=True)
     if res:quit()
     break
