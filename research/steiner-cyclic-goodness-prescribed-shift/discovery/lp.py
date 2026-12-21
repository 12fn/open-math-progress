from patch import *
import swiglpk as g, random
g.glp_term_out(0)
def opt(F,s,b,integer=True,weights=None,limit=100,allowed=None,eqs=None):
 v,D=F[:2];q=v//3
 opts=allowed if allowed!=None else labels(v,D)
 if not opts or q not in D:return
 P=g.glp_create_prob()
 g.glp_add_rows(P,len(D)+len(eqs or []))
 for i,x in enumerate(D):
  n=s-b*(x==q)
  g.glp_set_row_bnds(P,i+1,g.GLP_FX,n,n)
 for i,(test,n) in enumerate(eqs or []):
  g.glp_set_row_bnds(P,len(D)+i+1,g.GLP_FX,n,n)
 g.glp_add_cols(P,len(opts))
 I=g.intArray(5+len(eqs or []));A=g.doubleArray(5+len(eqs or []))
 ind={x:i+1 for i,x in enumerate(D)}
 for i,a in enumerate(opts,1):
  g.glp_set_col_bnds(P,i,g.GLP_LO,0,s)
  if integer:g.glp_set_col_kind(P,i,g.GLP_IV)
  if weights:g.glp_set_obj_coef(P,i,weights(a))
  j=0
  for x in set(a):
   j+=1;I[j]=ind[x];A[j]=a.count(x)
  for l,(test,n) in enumerate(eqs or []):
   if t:=test(a):j+=1;I[j]=l+1+len(D);A[j]=t
  g.glp_set_mat_col(P,i,j,I,A)
 m=g.glp_smcp();g.glp_init_smcp(m)
 m.presolve=g.GLP_ON
 r=g.glp_simplex(P,m)
 sol=None
 if not r and g.glp_get_status(P)==g.GLP_OPT:
  if not integer:sol={a:g.glp_get_col_prim(P,i) for i,a in enumerate(opts,1) if g.glp_get_col_prim(P,i)>1.e-6}
  else:
   u=g.glp_iocp();g.glp_init_iocp(u)
   u.tm_lim=limit;u.presolve=g.GLP_ON;u.mir_cuts=g.GLP_ON
   r=g.glp_intopt(P,u)
   if g.glp_mip_status(P) in (g.GLP_OPT,g.GLP_FEAS):sol={a:round(g.glp_mip_col_val(P,i)) for i,a in enumerate(opts,1) if g.glp_mip_col_val(P,i)>0.5}
 g.glp_delete_prob(P)
 return sol
def minsol(F,s,b,n=5,limit=100,**kwargs):
 sol=opt(F,s,b,limit=limit,**kwargs)
 if not sol:return
 for _ in range(n):
  new=opt(F,s,b,weights=lambda a:(1/(sol.get(a,0)+.4))*(.5+random.random()),limit=limit,**kwargs)
  if new and len(new)<=len(sol):sol=new
 return sol
def pr(F,sol):
 print(' '.join(name(F[1],a)+':%g'%j for a,j in sol.items()),flush=True)
def test(F,s,b,sc=4,limit=300000,n=5):
 R=minsol(F,s,b,n)
 if R:
  print(s,b,len(R),flush=True)
  pr(F,R)
  Z=solve(F,s,b,sc,limit,allowed=R,echo=True)
  show(F,Z)
  return Z
if __name__=='__main__':
 for h in [0,1]:
  for rad in [0,1,2]:
   F=build(9,h,rad=rad)
   info(F,4)
   for s,b in [(3,0),(5,2),(7,1),(11,2),(13,1),(13,4)]:
    test(F,s,b,n=1)
