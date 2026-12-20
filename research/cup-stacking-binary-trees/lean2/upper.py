"""Produce proof terms for the two sets of upper exports in F2."""
from gen import *
from bank_gen import pack
def emit(path,name,cargo=False):
 w,m,l=map(int,path.stem.split('_'))
 if l<0:return pack(path,name)
 mv=verify.check(read(path),w,m,l,'raw')[0]
 B=2<<m
 def loc(i):return i if i>0 else B+l+i-1
 pos=dict.fromkeys([loc(i) for i in range(1-l,B)],1)
 def enc():return hex(sum(n<<(10*i) for i,n in pos.items() if n))
 src=enc()
 blocks=[]
 for start in range(0,len(mv),24):
  n=0
  for k,(x,y) in enumerate(mv[start:start+24]):
   if x>0 and y>0:
    i,j=x,y;a=b=0
    while i!=j:
     if i>j:i>>=1;a+=1
     else:j>>=1;b+=1
   elif x>0:a,b=x.bit_length()-1,1-y
   elif y>0:a,b=1-x,y.bit_length()-1
   else:a,b=abs(x-y),0
   assert verify.dist(x,y)==a+b and max(a,b)<256
   x,y=loc(x),loc(y)
   assert pos[x]==a+b and pos[y]
   pos[y]+=pos[x];pos[x]=0
   n+=(x+(y<<16)+(a<<32)+(b<<40))<<(48*k)
  blocks.append(hex(n))
 data=','.join(blocks)
 if cargo:
  v=verify.check(read(path),w,m,l)
  y='⟨'+','.join(str(v.get(i,0)) for i in range(4))+'⟩'
  return f'def {name}d : List ℕ := [{data}]\ntheorem {name} : Rows.Cargo {m} {l} {w-m} (Rows.described {w} {y}) := Rows.cargo {m} {l} {w-m} {src} {enc()} {name}d {y} (by decide +kernel)',len(mv)
 return f'def {name}d : List ℕ := [{data}]\ntheorem {name} : ZP {m} {l} {w-m} := Tail.sound {m} {l} {w-m} {src} {enc()} {name}d (by decide +kernel)',len(mv)

if __name__=='__main__':
 extra = '--extra' in sys.argv
 name='ExtraUpper' if extra else 'Upper'
 levels=(31,37) if extra else (45,100)
 available=defaultdict(list)
 for nm in ['Chains','SmallData']+open('bank.list').read().split():
  for n,w,k,s in re.findall(r'theorem (bn\w+) : Band (\d+) (\d+) (\d+)',open(nm+'.lean').read()):
   available[int(w),int(k)].append((int(s),n))
 bankbands=defaultdict(list)
 allz={}
 if extra:
  for nm in open('upper.list').read().split():
   for n,w,k,s in re.findall(r'theorem (ub\w+) : Band (\d+) (\d+) (\d+)',open(nm+'.lean').read()):
    available[int(w),int(k)].append((int(s),n))
 for p in sorted((here/'bank').glob('*.gz')) + (sorted(Path('local/bank').glob('*.gz')) if extra else []):
  w,m,t=map(int,p.stem.split('_'))
  if t<0:bankbands[w,3 if t==-1 else 6].append((m,p))
  else:allz[m,t,w-m]=p
 
 needed={}
 proof=[]
 for L in levels:
  c=L+1
  for t in range(c):
   best={}
   for m in range(7,L-4):
    if (m,t,c) in allz:best[m]=((2<<m),[allz[m,t,c]])
    for k in ((3,6,2,1) if extra else (3,6)):
     if m-1-k not in best:continue
     cost,way=best[m-1-k]
     for s,p in available[m+c,k]+bankbands[m+c,k]:
      if s>m:continue
      a=cost+(0 if isinstance(p,str) or p in needed.values() else 2<<s)
      if a<best.get(m,[10**12])[0]:best[m]=(a,way+[(m,k,p)])
   assert L-5 in best,(L,t,list(best))
   _,(first,*rest)=best[L-5]
   m=int(first.stem.split('_')[1])
   nm=f'up{L}_{t}_{m}'
   needed[nm]=first
   for m,k,p in rest:
    n=f'up{L}_{t}_{m}'
    if isinstance(p,str):b=p
    else:
     b=('ex' if extra else '')+f'ub{m+c}_{k}'
     needed[b]=p
    proof.append(f'theorem {n} : ZP {m} {t} {c} := ZP.shave (K := {k}) {nm} (by decide +kernel) (by decide +kernel) {b}')
    nm=n
   f=f'upAll{L}'
   if t==0:proof.append(f'theorem {f}_0 : ∀ t, 0 ≤ t → t < 0 → ZP {L-5} t {c} := rangeNil 0')
   proof.append(f'theorem {f}_{t+1} : ∀ t, 0 ≤ t → t < {t+1} → ZP {L-5} t {c} := rangeSucc {nm} {f}_{t}')
  proof.append(f'theorem {f} (t) (ht : t ≤ {L}) : ZP {L-5} t {c} := {f}_{c} t (Nat.zero_le _) (Nat.lt_succ_of_le ht)')
 chunks=[];bins=[];total=0
 print(len(needed), Counter((int(p.stem.split('_')[1]),n.startswith('ub'))for n,p in needed.items()))
 for nm,p in sorted(needed.items()):
  lit,cost=emit(p,nm)
  if not chunks or total+cost>20000:
   bins.append(name+'Data'+str(len(chunks)))
   chunks.append(new(bins[-1],'TailReplay'))
   total=0
  total+=cost
  chunks[-1].append(lit)
 for n,v in zip(bins,chunks):save(n,v)
 Path(name.lower()+'.list').write_text(' '.join(bins)+'\n')
 save(name,new(name,('Upper ' if extra else 'Chains ')+' '.join(bins))+proof+[f'#print axioms upAll{L}' for L in levels])
