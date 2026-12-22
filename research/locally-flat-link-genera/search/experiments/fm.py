from ribbon import *
from form import build
from sympy import symbols, factor_list
def form(L):
 s,N=raw(L);p={v:u for u,v in N.items()}
 return build([(p[2*i],2*i,p[2*i+1],2*i+1,h) for i,h in enumerate(s)])
def poly(K):
 W=form(K);k=W.nrows()
 from flint import fmpq_poly
 t=symbols('t')
 import sympy as S
 x=S.interpolate([(i,int((W*i-W.transpose()).det())) for i in range(k+1)],t)
 f=factor_list(x,t)[1]
 return f,all(m%2==0 or ((a.subs(t,1/t)*t**S.degree(a,t)).expand(),m) in f and (a.subs(t,1/t)*t**S.degree(a,t)).expand()!=a or a==t for a,m in f)
if __name__=='__main__':
 for line in open('sigs.log'):
  name,size,D,sig,op=line.split(' ',4)
  K=R.Link.fromKnotSig(sig)
  f,ok=poly(K)
  if ok:print(name,size,D,sig,f,flush=True)
