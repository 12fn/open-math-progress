"""Translate aggregate allocations to Lean. Only the raw assignments carry information."""
from explore import *
import packing
from collections import defaultdict
def tag(seq):
 return f'⟨{sum(seq.values())},{hex(sum(n<<(x*48) for x,n in seq.items()))}⟩'
def stock(p,m,k):
 return f'stk{p}_{m}_{k}'
def batch(z,x,n):
 assert x<256 and n<2**32 and len(z)<256
 a=x+(n<<8)+(len(z)<<40)
 for i,(p,k) in enumerate(z):
  assert p<256 and k<256
  a+=(p+(k<<8))<<(48+i*16)
 return hex(a)
def distribute(zero,upper):
 # Track upper packets on all bins. Bins with identical data remain batched.
 cur=Counter({(d,d,()):n for d,n in zero.items() if n})
 for size,count in sorted(upper.items(),reverse=True):
  out=Counter()
  rounds,extra=divmod(count,sum(cur.values()))
  for (d,orig,s),n in sorted(cur.items(),reverse=True):
   k=min(n,extra);extra-=k
   for many,a in [(k,rounds+1),(n-k,rounds)]:
    if many:out[d-size*a,orig,s+(((size,a),) if a else ())]+=many
  cur=out
 return cur
def certify(w,bins,p,m,g,plan):
 bias,k,r=plan
 V=wide(p,m)
 v=[a*(g-r)+b*r for a,b in zip(V[k],V[k+int(bool(r))])]
 req=[]
 bins_by=defaultdict(list)
 for (d,orig,z),n in bins.items():
  cnt=max((d+p-1)//p,min(d//(p-3),(6*d+3*p-9+(bias*d)//p)//(6*p-9)))
  req.append((d,n,cnt))
  bins_by[d].append((orig,z,n))
 output=[]
 for d,n,sel in packing.allocate(p,v,req):
  while n:
   orig,z,left=bins_by[d].pop()
   num=min(left,n)
   ps=tuple((p-i,k) for i,k in enumerate(sel) if k)+z
   assert all(k>0 for _,k in ps) and sum(x*k for x,k in ps)==orig
   output.append(batch(ps,w-orig,num))
   if left>n:bins_by[d].append((orig,z,left-n))
   n-=num
 assert not any(bins_by.values())
 a,b=stock(p,m,k),stock(p,m,k+int(bool(r)))
 return f'(blend {a} {b} {g-r} {r})','['+','.join(output)+']',{(p,m,k),(p,m,k+int(bool(r)))}

def record(row,upper=su.upper):
 kind,c,L,m,k,q,plans=row
 W=c+L if kind==1 else c
 H=2**L if kind==1 else ((15<<(L-4)) if kind==0 else (127<<(L-7)))
 Q=15<<(m-3);b=k-q
 stocks=set();bl=[];recs=[]
 for side,z in enumerate((-1,1) if kind==1 else (0,)):
  n=k*W-H-z
  x=(n*(W-1)-15*(n-b)-8*b)%Q
  x+=((b-x)//(2*Q))*Q
  one={W-16:n-b,W-10:x,W-9:b-x}
  zero={W-15:k-n-b,W-6:x,W-7:b-x}
  result=[]
  for j,(a,p,u) in enumerate([(zero,2*L,upper(L,z) if kind else {}),(one,2*L-1,{})]):
   bins=distribute(a,u)
   mass=sum(d*cnt for (d,_,_),cnt in bins.items())
   assert mass%Q==0
   donors,part,keys=certify(W-j,bins,p,m,mass//Q,plans[2*side+1-j])
   stocks|=keys;bl.append(donors);result.append(part)
  recs.append(f'⟨{k-n-b},{n-b},{x},{b-x},' + ','.join(result)+'⟩')
 args=' '.join(bl+recs)
 proof=f'(m := {L-1}) (s := {m}) (z := {q//(1<<(m-3))})'
 if kind==0: prefix=f'theorem rowB{W} : Band {W} 3 {L} := bRow {proof}'
 elif kind==1:prefix=f'theorem rowX{c}_{L} : ZP {L} 1 {c} := xRow {proof} (c := {c}) top{L}'
 else:prefix=f'theorem rowS{W} : Band {W} 6 {L} := sRow {proof} cap{L}'
 return f'{prefix} {args} (by decide +kernel)',stocks
def module(imports):
 return [''.join('import '+i+'\n' for i in imports)+'''namespace Cup.Rows
open Large
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000''']
def save(name,out):
 Path(name+'.lean').write_text('\n'.join(out)+'\nend Cup.Rows\n')
