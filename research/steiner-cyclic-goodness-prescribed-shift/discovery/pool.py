from run15 import *
def data0(h=0,rad=1,cr=0,den=1):
 # a multiple of 600 plus 1
 t=600+h;a=t+1;v=18*a-3;N=7*a;H=9*a-2
 mid=[d for d in range(a,N+1) if min((d*den)%a,(-d*den)%a)<=rad*den]
 mid+=[d for d in (6*a-1,6*a,5*a+1) if d not in mid]
 return v,sorted(mid)
def mine(F,goals,lim=200,seed=0):
 v,D=F[:2];q=v//3;a=q//6+1;t=a-1;k=5*a;N=7*a
 P=g.glp_create_prob()
 cols=[];rows=[]
 def eq(n):
  rows.append(n);return len(rows)
 idx=[{x:eq(-b*int(x==q)) for x in D} for s,b in goals]
 cnt=eq(2);total=eq(8);small=eq(0)
 def af(d):
  z=round(d*2/a);return z,2*d-z*a
 rng=random.Random(seed)
 for x in D:
  coeff=[(idx[j][x],-s) for j,(s,b) in enumerate(goals)]
  if a<=x<=N:
   z,w=af(x);sg=1 if x>=k else -1
   coeff.extend([(cnt,2 if x>=k else -1),(total,z*sg/2),(small,w*sg)])
  cols.append((x,-1,coeff,1,1,rng.uniform(.7,1.3)))
 opts=labels(v,D)
 for j,(s,b) in enumerate(goals):
  for r in opts:
   cols.append((r,j,[(idx[j][x],r.count(x)) for x in set(r)],0,s,0))
 g.glp_add_rows(P,len(rows))
 for i,n in enumerate(rows,1):g.glp_set_row_bnds(P,i,g.GLP_FX,n,n)
 g.glp_add_cols(P,len(cols))
 I=g.intArray(10);U=g.doubleArray(10)
 for i,(x,j,L,lo,hi,w) in enumerate(cols,1):
  if j==-1 and (x==q or x<a or x>N):g.glp_set_col_bnds(P,i,g.GLP_FX,1,1)
  else:g.glp_set_col_bnds(P,i,g.GLP_DB,0,hi)
  g.glp_set_col_kind(P,i,g.GLP_IV);g.glp_set_obj_coef(P,i,w)
  for l,(m,u) in enumerate(L,1):I[l]=m;U[l]=u
  g.glp_set_mat_col(P,i,len(L),I,U)
 m=g.glp_iocp();g.glp_init_iocp(m)
 m.presolve=g.GLP_ON;m.tm_lim=lim;m.fp_heur=g.GLP_ON;m.mir_cuts=g.GLP_ON
 r=g.glp_intopt(P,m)
 sol=None
 if g.glp_mip_status(P) in (g.GLP_OPT,g.GLP_FEAS):
  d=[];RR=[{} for _ in goals]
  for i,(x,j,*_) in enumerate(cols,1):
   e=round(g.glp_mip_col_val(P,i))
   if e>0:
    if j==-1:d.append(x)
    else:RR[j][x]=e
  sol=((v,d,[],[]),RR)
 g.glp_delete_prob(P)
 return sol
def opts(a):
 H=9*a-2;N=7*a;lo=[1,a-1]
 for i in range(-3,3):
  for j in range(-2,1):
   highs=sorted([H+j,8*a-1-j,8*a+i,8*a+i+1])
   if len(set(highs))==4:yield lo+highs
 for i in [-2,-1,0,1]:
  yield lo+[8*a-1,H,17*a//2+i,17*a//2+i+1]
 for high in itertools.combinations([N+1,N+2,8*a-2,8*a-1,8*a,8*a+1,H-1,H],4):
  if (sum(high)-a)%a in list(range(12))+list(range(a-12,a)):
   yield lo+list(high)
def run(h,rad,den,s,b):
 v,D=data0(h,rad,den=den)
 g=[(3,0),(s,b)]
 for i,E in enumerate(opts(601+h)):
  F=v,sorted(D+E)
  ans=mine(F,g,400,i)
  if ans:
   G,R=ans
   print(E,len(G[1]),G[1],flush=True)
   store('mined',E,(G,R,g))
   A=tile(G,[(3,0)],6 if den==1 and all(x%300<80 or x%300>220 for x in G[1]) and all(x%600<100 or x%600>500 for x in G[1]) else 12,500000,[R[0]],echo=True)
   B=tile(G,[(s,b)],12,500000,[R[1]],echo=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
