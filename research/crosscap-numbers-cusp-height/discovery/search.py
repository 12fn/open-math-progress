"""Search for cusp certificates, starting from SnapPy floats and refining with Newton steps.
Nothing here is trusted by the checkers."""
import json, math, sys, snappy
from pathlib import Path
from flint import acb, acb_mat,ctx
from database_knotinfo import link_list
from solve import setup,develop,V
ctx.prec=288
knots=['12n_'+i for i in open('knots').read().split()]
rows={r['name']:r for r in link_list()[1:]}
def improve(g,Z,tr):
 E,L,*_=setup(g)
 last=next(l for l in L if l[2:]==tr)
 n=len(g);E=E[:-1]+[last[0]]
 rows=[[(j,e) for j,e in enumerate(row) if e] for row in E]
 Z=list(map(acb,Z))
 for _ in range(3):
  S=[y for z in Z for y in (z,1/(1-z),1-1/z)]
  D=[y for z in Z for y in (1/z,1/(1-z),-1/(z*(1-z)))]
  J=acb_mat(n,n);F=acb_mat(n,1)
  for i,row in enumerate(rows):
   f=acb(1 if i<n-1 else last[1])
   for j,e in row:
    f*=S[j]**e
    J[i,j//3]+=e*D[j]
   F[i,0]=1-1/f
  dz=J.solve(F)
  Z=[(z-dz[i,0]).mid() for i,z in enumerate(Z)]
 if any(not z.is_finite() or z.imag<=0 for z in Z):raise ValueError()
 return [[int(floatval.mid().man_exp()[0]) * 10**64 * (1<<max(0,floatval.mid().man_exp()[1])) // (1<<max(0,-floatval.mid().man_exp()[1])) for floatval in (z.real,z.imag)] for z in Z]
def attempt(pd,seed,canon):
 snappy.set_rand_seed(seed)
 M=snappy.Link(pd).exterior()
 if canon:M.canonize()
 if M.solution_type(enum=True)!=1:return
 g=[list(zip(*x)) for x in M._get_tetrahedra_gluing_data()]
 Z=[complex(z) for z in M.tetrahedra_shapes('rect')]
 T,L=develop(g,Z)
 p=M._get_cusp_indices_and_peripheral_curve_data()[1]
 mu=sum(t*p[4*i][4*v+f] for _,t,i,v,f in L)/2
 A=R=H=0
 for (i,v),X in T.items():
  a,b,c=X.values()
  D=abs(((a-b).conjugate()*(a-c)).imag)
  A+=D/2
  x,y,z=sorted([abs(a-b),abs(b-c),abs(c-a)])
  R=max(R,z/2 if z*z>x*x+y*y else x*y*z/(2*D))
  for w in X:
   j,k=set(V)-{v,w}
   H=max(H,math.sqrt(abs((X[w]-X[j])*(T[i,w][v]-T[i,w][j]))))
 if R>H*(1+1e-8):return
 h=math.ceil(H*1.00000002*10**10)
 est=A/abs(mu)/H
 low=math.floor(est*1e6-0.1*est)
 high=math.ceil(est*1e6+0.1*est)
 tr=min(L,key=lambda r:r[0])[2:]
 return dict(seed=seed,canon=canon,faces=g,centers=improve(g,Z,tr),loop=tr,level=h,lo=low,hi=high)
def run(name):
 file=Path('geometry',name+'.json');file.parent.mkdir(exist_ok=True)
 if file.exists():return
 pd=json.loads(rows[name]['pd_notation'])
 for seed in range(30):
  for canon in [0,1]:
   try:d=attempt(pd,seed,canon)
   except (ArithmeticError,RuntimeError,ValueError,AssertionError):continue
   if d:
    file.write_text(json.dumps(d,default=int,separators=(',',':'))+'\n')
    print(name,seed,canon,d['lo'],d['hi'],flush=True);return
 print('FAILED',name,flush=True)
if __name__=='__main__':
 for name in knots if len(sys.argv)==1 else sys.argv[1:]:run(name)
