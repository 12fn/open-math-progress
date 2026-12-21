from star import *
from ordinary import *
def find(h):
 a=601+h
 dm=[a,2*a,4*a-1,5*a-1,6*a-1,7*a-1,7*a]
 for rad in (1,2,3,4):
  R=remiddle(15,h,[],dm,rad=rad,cap=500)
  if R:print(h,R,flush=True);return
def ends(b):
 t=240+b
 for rad in [1,2,3,4,5]:
  R=epcase(b,[],[1,t,1000+t-1,1000+t,1000+t+1,1000+2*t],rad,50000)
  if R:print(b,R,flush=True);return
if __name__=='__main__':
 if int(sys.argv[1])==0:
  for h in [0,1]:find(h)
 else:
  for b in range(4):ends(b)
