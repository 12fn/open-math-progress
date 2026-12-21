from numerical import *
from flex import flex,tile
def run(t,shift):
 s=6*t+5;v=3*s
 seen=set()
 z=[]
 for rad in (6,7,8,9):
  for g0 in range(1,s//2+1):
   D=[x for x in range(1,v//2+1) if abs((x*g0+s//2)%s-s//2)<=rad]
   for p in (7,10,13,16,19):
    if not opt((v,D),p,1,False):continue
    z.append((rad,g0,p,D))
 print(len(z),flush=True)
 for rad,g0,p,D in z[shift::2]:
   for j in range(3):
    T=mine(v,D,p,1,500,seed=j,penalty=1)
    if not T:continue
    d,R=T
    if (p,tuple(d)) in seen:break
    seen.add((p,tuple(d)))
    print(t,rad,g0,p,len(d),flush=True)
    A=sorted(set(range(1,v//2+1))-set(d))
    C=opt((A[0]*3,A),1,0,limit=300,allowed=labels(v,A))
    if C:
     print('feasible',d,flush=True)
     G=(v,d,[],list(C))
     store('tinyg',t,([],G,[R],s))
     if not tile(G,[(p,1)],g0,200000,[R]):continue
     print('color',p,flush=True)
     for a in (3,6):
      if not any((s-p*i)%a==0 for i in range(s//p+1)):continue
      if tile(G,[(a,0)],g0,300000):
       Z=flex(G,[(a,0),(p,1)],g0,1000000,allowed=[labels(v,d),R],radius=4,echo=True)
       if Z:store('d10win',t,(Z,[]));return
if __name__=='__main__':run(*map(int,sys.argv[1:]))
