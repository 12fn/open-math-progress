"""Produce the flexible allocations, small direct plays and receiver-group witnesses."""
from lowplan import *
from upper import emit
from bank_gen import pack
from collections import Counter
from pathlib import Path
ch=json.load(open('selected.json'))
don=set();plates=set();tops=set();caps=set()
def build(r):
 kind,c,L,m,z,items=r
 w=c+L if kind==1 else c
 p=2*L
 title=term(r)
 head=f'theorem {title} : '
 args=[];lists=[]
 for (tiles,t0,t1),side in zip(items,(-1,1) if kind==1 else (0,)):
  D=[Counter(),Counter()]
  mix=''
  for q,j,d,n in tiles:
   for x,i in spec(q,j,d):D[i][w-i-x]+=n
   key=(q,j,d);plates.add(key)
   tm=f'(copies {name(*key)} {n})'
   mix=f'(stack {mix} {tm})' if mix else tm
  args.append(mix)
  ps=[]
  for i,t in enumerate((t0,t1)):
   u={} if not kind or i else su.upper(L,side) if kind==1 else su.cap(L,side)
   bins=spread(p-i,D[i],u)
   mass=sum(d*cnt for (d,_,_),cnt in bins.items())
   Q=15<<(m-3)
   assert mass%Q==0
   blend,part,ns=certify(w-i,bins,p-i,m,mass//Q,t)
   args.append(blend.replace('stk','tiny'))
   don.update(ns)
   ps.append(part)
  lists.append('⟨'+','.join(ps)+'⟩')
 more=f' (m := {L-1}) (s := {m}) (z := {z})'
 if kind==1:tops.add(L);head+=f'ZP {L} 1 {c} := flexX{more} (c := {c}) top{L}'
 elif kind==0:head+=f'Band {w} 3 {L} := flexB{more}'
 else:caps.add(L);head+=f'Band {w} 6 {L} := flexS{more} cap{L}'
 return head+' '+' '.join(args+lists)+' (by decide +kernel)'
def name(q,j,d):return f'plate{q}_{j}_{d+2}'
def tile(q,j,d):
 path=Path(f'local/plates/p{q}_{j}_{d}.gz')
 mv=verify.read(path)
 pos=dict.fromkeys(range(1,256),1)
 def enc(p):return hex(sum(n<<(10*i)for i,n in p.items()if n))
 src=enc(pos)
 dst=enc(verify.old.play(pos,mv))
 data=[]
 for start in range(0,len(mv),24):
  n=0
  for k,(x,y) in enumerate(mv[start:start+24]):
   i,jj=x,y;a=b=0
   while i!=jj:
    if i>jj:i>>=1;a+=1
    else:jj>>=1;b+=1
   n+=(x+(y<<16)+(a<<32)+(b<<37))<<(42*k)
  data.append(hex(n))
 vs=[Counter(),Counter()]
 for a,i in spec(q,j,d):vs[i][a]+=1
 lab=' '.join(tag(v)for v in vs)
 def num(v):return '['+','.join(str(a)for a in v.elements())+']'
 ns=' '.join(num(v) for v in vs)
 nm=name(q,j,d)
 return f'def {nm}d : List ℕ := [{",".join(data)}]\ntheorem {nm} : Plate {lab} := plate {src} {dst} {nm}d {ns} (by decide +kernel)',len(mv)
def combine(indices,ix,limit,items):
 out=[];cost=0;chunk=[]
 for entry,n in items:
  if not chunk or cost+n>limit:
   chunk=module(indices);cost=0
   if indices==["Bank"]:chunk[0]=chunk[0].replace("open Large","")
   out.append((ix+str(len(out)),chunk))
  chunk.append(entry)
  cost+=n
 for nm,chunk in out:save(nm,chunk)
 return [nm for nm,_ in out]
def write(tag,l):Path(tag+'.list').write_text(' '.join(l)+'\n')
moves=[pack(verify.here/file,nm) for nm,file in sorted(ch['files'].items()) if nm.startswith('small')]
write('short',combine(['Bank'],'ShortData',19500,moves))
print('Direct',len(moves),sum(n for _,n in moves),flush=True)
rows=[(build(r),2 if r[0]==1 else 1)for r in ch['rows']]
supply=[tile(*v)for v in sorted(plates)]
print('Tiles',len(supply),sum(n for _,n in supply),flush=True)
for p,m,k in sorted(don):
 path=locate(f'wide/{p}_{m}_{k}_20.gz')
 assert path
 nm=f'tiny{p}_{m}_{k}'
 dec,n=pack(path,'raw'+nm,True)
 v=tag({p-i:t for i,t in enumerate(wide(p,m)[k])})
 dec+=f'\ntheorem {nm} : Stock {p} {m} {v} := stock raw{nm} _ rfl'
 supply.append((dec,n))
print('Donor count',len(don),'tops',tops,'caps',caps,flush=True)
found={}
def cargo(m,t,c):
 w=m+c
 fn=locate(f'bank/{w}_{m}_{t}.gz')
 if fn:
  nm=f'luc{w}_{m}_{t}'
  if nm not in found:supply.append(emit(fn,nm,True));found[nm]=True
  return nm
 for d,k in [(4,-1)]:
  for s in range(7,min(12,m)+1):
   if pop(w,s,k) and su.zz(m-d,t,c):
    st=f'lub{w}_{s}'
    if st not in found:
     path=locate(f'bank/{w}_{s}_{k}.gz')
     dec,n=pack(path,'raw'+st,True)
     v=tag(pop(w,s,k))
     dec+=f'\ntheorem {st} : Stock {w} {s} {v} := stock raw{st} _ rfl'
     supply.append((dec,n));found[st]=True
    return f'(Cargo.step (m := {m-d}) (c := {c}) {cargo(m-d,t,c)} {st} (by decide +kernel) (by decide +kernel))'
 raise KeyError((m,t,c))
joins=[]
for L in sorted(tops):
 if 22<=L<=27:continue
 x,y=(cargo(L-5,t,L+1) for t in (2,0))
 a,b=(tag(su.upper(L,z)) for z in (1,-1))
 joins.append(f'theorem top{L} : Upper {L-1} {a} {b} := upper (m := {L-5}) {x} {y}')
for L in sorted(caps):
 w=L*2-4
 l,data=su.cdict()[w,2]
 counts=verify.old.check_shave(data)[3]
 y='⟨'+','.join(str(counts.get(i,0)) for i in range(4))+'⟩'
 joins.append(f'theorem cap{L} : Cap {L-1} {tag(su.cap(L,0))} := capCert bn{w}_2d {y} {L-5} (by decide +kernel)')
sup=combine(['Plates'],'TileData',17000,supply)
write('tile',sup)
save('Sources',module(sup+['Flex','Ingredients'])+joins)
write('flex',combine(['Sources'],'FlexData',270,rows))
print('Total supply',len(supply),sum(n for _,n in supply),flush=True)
