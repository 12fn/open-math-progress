"""Emit the instances of Records and Seven."""
from row_gen import *
from upper import emit
from bank_gen import pack
import json

ch=json.load(open('chosen.json'))
don=set()
levels=set()
caps=set()
def combine(indices,ix,limit,items):
 out=[];cost=0;chunk=[]
 for entry,n in items:
  if not chunk or cost+n>limit:
   chunk=module(indices);cost=0
   out.append((ix+str(len(out)),chunk))
  chunk.append(entry)
  cost+=n
 for nm,chunk in out:save(nm,chunk)
 return [nm for nm,_ in out]
allrows=[]
for row in ch['rows']:
 x,w,L=row[:3]
 if x==1:levels.add(L)
 if x==2:caps.add(L)
 term,needs=record(row,su.cap if x==2 else su.upper)
 allrows.append((term,(4 if x==1 else 2 if x==2 else 1)))
 don.update(needs)
sup=[]
found={}
def band(path,nm):
 if path in found:return found[path]
 decl,cost=pack(path,'raw'+nm,True)
 w,m,*_=map(int,path.stem.split('_'))
 pos=verify.check(verify.read(path),w,m,-1)
 z=tag({w-i:n for i,n in pos.items()})
 decl+=f'\ntheorem {nm} : Stock {w} {m} {z} := stock raw{nm} _ rfl'
 sup.append((decl,cost))
 found[path]=nm
 return nm
for p,m,k in sorted(don):
 band(verify.here/f'wide/{p}_{m}_{k}_20.gz',stock(p,m,k))
def cargo(m,t,c):
 w=m+c
 fn=verify.here/f'bank/{w}_{m}_{t}.gz'
 if fn.exists():
  nm=f'capRaw{w}_{m}_{t}'
  sup.append(emit(fn,nm,True))
  return nm
 for d,k in [(4,-1)]:
  for s in range(7,min(12,m)+1):
   if pop(w,s,k) and su.zz(m-d,t,c):
    st=band(verify.here/f'bank/{w}_{s}_{k}.gz',f'topBand{w}_{s}')
    return f'(Cargo.step (m := {m-d}) (c := {c}) {cargo(m-d,t,c)} {st} (by decide +kernel) (by decide +kernel))'
 raise KeyError((m,t,c))
joins=[]
for L in sorted(levels):
 x,y=(cargo(L-5,t,L+1) for t in (2,0))
 a,b=(tag(su.upper(L,z)) for z in (1,-1))
 joins.append(f'theorem top{L} : Upper {L-1} {a} {b} := upper (m := {L-5}) {x} {y}')
for L in sorted(caps):
 w=L*2-4
 l,data=su.cdict()[w,2]
 counts=verify.old.check_shave(data)[3]
 y='⟨'+','.join(str(counts.get(i,0)) for i in range(4))+'⟩'
 joins.append(f'theorem cap{L} : Cap {L-1} {tag(su.cap(L,0))} := capCert bn{w}_2d {y} {L-5} (by decide +kernel)')
sn=combine(['Seven'],'ReserveData',15500,sup)
save('Ingredients',module(sn+['SmallData'])+joins)
rn=combine(['Ingredients'],'RecordData',720,allrows)
Path('reserve.list').write_text(' '.join(sn)+'\n')
Path('records.list').write_text(' '.join(rn)+'\n')
print(len(sn),len(rn),len(allrows),len(sup),sum(n for _,n in sup))
