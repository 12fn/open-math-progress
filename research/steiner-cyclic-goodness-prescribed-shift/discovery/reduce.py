from lp import *
def reduce(F,goals,limit=200,how=0,allowed=None,seed=0):
 v,D=F[:2];q=v//3
 opts=allowed if allowed!=None else labels(v,D)
 if not opts or q not in D:return
 P=g.glp_create_prob()
 g.glp_add_rows(P,len(D)*len(goals))
 cols=[]
 rng=random.Random(seed)
 for j,(s,b) in enumerate(goals):
  for i,x in enumerate(D):
   n=s-b*(x==q)
   g.glp_set_row_bnds(P,i+1+len(D)*j,g.GLP_FX,n,n)
  for a in opts:
   cols.append((a,[(j,1)],0))
 for a in opts:
  if len(set(a))==3 and q not in a:
   w=1+rng.uniform(-.04,.04)
   if how==1:w+=int(a in (F[3] if len(F)>3 else []))
   if how==2:w+=.04*sum(abs(off(v,x,4 if v%18==9 else 12)) for x in a)
   cols.append((a,list(enumerate(s for s,b in goals)),-w))
 g.glp_add_cols(P,len(cols))
 I=g.intArray(1+3*len(goals));A=g.doubleArray(1+3*len(goals))
 ind={x:i+1 for i,x in enumerate(D)}
 for i,(a,pairs,w) in enumerate(cols,1):
  g.glp_set_col_bnds(P,i,g.GLP_LO,0,1)
  g.glp_set_col_kind(P,i,g.GLP_IV)
  g.glp_set_obj_coef(P,i,w)
  j=0
  for l,m in pairs:
   for x in set(a):
    j+=1;I[j]=ind[x]+len(D)*l;A[j]=a.count(x)*m
  g.glp_set_mat_col(P,i,j,I,A)
 m=g.glp_smcp();g.glp_init_smcp(m)
 m.presolve=g.GLP_ON
 r=g.glp_simplex(P,m)
 sol=None
 if not r and g.glp_get_status(P)==g.GLP_OPT:
  u=g.glp_iocp();g.glp_init_iocp(u)
  u.tm_lim=limit;u.presolve=g.GLP_ON;u.mir_cuts=g.GLP_ON;u.fp_heur=g.GLP_ON
  r=g.glp_intopt(P,u)
  if g.glp_mip_status(P) in (g.GLP_OPT,g.GLP_FEAS):
   fix=[a for i,(a,pairs,w) in enumerate(cols,1) if w and g.glp_mip_col_val(P,i)>.5]
   rows=[{a:round(g.glp_mip_col_val(P,i)) for i,(a,pairs,w) in enumerate(cols,1) if not w and pairs[0][0]==j and g.glp_mip_col_val(P,i)>.5} for j in range(len(goals))]
   small=sorted(set(D).difference(*(set(a) for a in fix)))
   sol=((v,small,F[2],fix),rows)
 g.glp_delete_prob(P)
 return sol
def brief(F,goals,lim=200,scale=4,seed=0,how=0):
 ans=reduce(F,goals,lim,how,seed=seed)
 if ans:
  G,Rs=ans
  print('reduce',goals,len(G[1]),G[1],flush=True)
  for (s,b),R in zip(goals,Rs):
   pr(G,R)
   solve(G,s,b,scale,allowed=R,echo=True)
  return ans
if __name__=='__main__':
 for h in [0,1]:
  F=build(9,h,rad=1+h)
  for goals in [[(5,2)],[(7,1)],[(3,0),(5,2)],[(3,0),(7,1)],[(5,2),(7,1)]]:
   brief(F,goals,1000)
