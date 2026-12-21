from ordinary import *
from run15 import store
def mine(v,D,s,b,lim=200,seed=0,penalty=1,force=()):
 P=g.glp_create_prob()
 t=v//18;q=v//3;k=5*t+5;H=v//2;M=H-2*t;B=4*M-2*t;C=B-6*t
 def w(d):return max(-C,6*d-B) if d<k else max(C//2,2*B-6*d)
 S=4*t+8
 rng=random.Random(seed)
 opts=labels(v,D)
 g.glp_add_rows(P,len(D)+1)
 g.glp_set_row_bnds(P,len(D)+1,g.GLP_UP,0,S)
 g.glp_add_cols(P,len(D)+len(opts))
 I=g.intArray(6);U=g.doubleArray(6)
 ind={x:i+1 for i,x in enumerate(D)}
 for j,x in enumerate(D,1):
  g.glp_set_row_bnds(P,j,g.GLP_FX,-b if x==q else 0,-b if x==q else 0)
  g.glp_set_col_bnds(P,j,g.GLP_FX if x==q or x in force else g.GLP_DB,1 if x==q or x in force else 0,1)
  g.glp_set_col_kind(P,j,g.GLP_IV)
  g.glp_set_obj_coef(P,j,1+rng.uniform(-.4,.4)-.05*w(x))
  I[1]=j;U[1]=-s;I[2]=len(D)+1;U[2]=w(x)
  g.glp_set_mat_col(P,j,2,I,U)
 for j,A in enumerate(opts,len(D)+1):
  g.glp_set_col_bnds(P,j,g.GLP_LO,0,s)
  g.glp_set_col_kind(P,j,g.GLP_IV)
  g.glp_set_obj_coef(P,j,penalty*rng.random()/s)
  for l,x in enumerate(set(A),1):I[l]=ind[x];U[l]=A.count(x)
  g.glp_set_mat_col(P,j,l,I,U)
 m=g.glp_iocp();g.glp_init_iocp(m)
 m.presolve=g.GLP_ON;m.tm_lim=lim;m.fp_heur=g.GLP_ON;m.mir_cuts=g.GLP_ON
 g.glp_intopt(P,m)
 sol=None
 if g.glp_mip_status(P) in (g.GLP_OPT,g.GLP_FEAS):
  d=[x for j,x in enumerate(D,1) if g.glp_mip_col_val(P,j)>.5]
  R={A:round(g.glp_mip_col_val(P,j)) for j,A in enumerate(opts,len(D)+1) if g.glp_mip_col_val(P,j)>.5}
  sol=d,R
 g.glp_delete_prob(P)
 return sol
