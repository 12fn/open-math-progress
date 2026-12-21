from reduce import *
sys.path.insert(0,'base')
from formulas import near
from base.endpoints import positions
def full(r,h,ne=0,rad=1,epr=2,E=0,M=2,A=2,B=4,U=0,den=1,epden=1):
 t=600+h;N=7*t+r//2-2*E
 extra=[];es=[]
 for x,y in (near if ne else positions)(t+E):
  a,b,c=y-x,N+x,min(18*t+r-N-y,N+y)
  if min(min(i%(300//epden),-i%(300//epden)) for i in (a,b,c))<=epr:
   extra.extend([a,b,c]);es.append((a,b,c))
 v,D,J,R=build(r,h,E,ne,U,A,B,M,rad,extra=extra,den=den)
 return v,D,J,es
def test(h,E=0,epden=1):
 t=600+h
 for s,b in [(7,1),(11,2),(5,1)]:
  ne=(sum(range(t+E+1,7*t+8-2*E))+b)%2
  F=full(15,h,ne,rad=2,epr=8,E=E,epden=epden)
  print(h,E,s,b,ne,len(F[1]),flush=True)
  R=opt(F,s,b,integer=False,weights=lambda a:0 if a in F[3] else 1)
  if R:
   print('LP')
   for a,j in R.items():
    if a[1]>=3005+5*h and a not in F[3]:print(a,round(j,4),flush=True)
if __name__=='__main__':
 for h in range(4):test(h)
