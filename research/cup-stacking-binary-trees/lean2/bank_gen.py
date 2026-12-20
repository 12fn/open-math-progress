"""Pack expanded, untrusted bank moves, including the two distances to the LCA."""
import verify
from verify import old,read
def pack(path,name,exact=False):
 w,m,l,*extra=map(int,path.stem.split('_'))
 if extra:l=-1
 mv=verify.check(read(path),w,m,l,'raw')[0]
 if l<0:
  K={-1:3,-2:6}[l]
  ty=f'Band {w} {K} {m}'
  proof=f'Fast.fastBand_sound {w} {K} {m}'
  pos=dict.fromkeys(range(1,2<<m),1)
 else:
  ty=f'Z {m} {l} {w-m}'
  proof=f'Fast.fastZ_sound {m} {l} {w-m}'
  def loc(i): return old.shift(i,1<<l) if i>0 else 1<<(l+i-1)
  mv=[(loc(x),loc(y)) for x,y in mv]
  pos=dict.fromkeys([loc(i) for i in range(1-l,2<<m)],1)
 def enc(p):return hex(sum(n<<(10*i) for i,n in p.items() if n))
 src=enc(pos)
 dst=enc(old.play(pos.copy(),mv))
 blocks=[]
 for start in range(0,len(mv),24):
  n=0
  for k,(x,y) in enumerate(mv[start:start+24]):
   i,j=x,y;a=b=0
   while i!=j:
    if i>j:i>>=1;a+=1
    else:j>>=1;b+=1
   assert max(x,y)<65536 and max(a,b)<32
   n+=(x+(y<<16)+(a<<32)+(b<<37))<<(42*k)
  blocks.append(hex(n))
 data=','.join(blocks)
 if exact:
  vec=verify.check(read(path),w,m,l)
  v='⟨'+','.join(str(vec.get(i,0)) for i in range(4))+'⟩'
  ty=f'IsState {w} {m} {v}'
  if m>=14:
   lines=[f'def {name}p0 : ℕ := {src}']
   proof=''
   for k,j in enumerate(range(0,len(blocks),128)):
    ms=','.join(blocks[j:j+128])
    end=enc(old.play(pos,mv[24*j:24*(j+128)]))
    lines.append(f'def {name}p{k+1} : ℕ := {end}')
    lines.append(f'def {name}d{k} : List ℕ := [{ms}]')
    lines.append(f'theorem {name}e{k} : Fast.via {2<<m} {name}d{k} {name}p{k} = {name}p{k+1} := by decide +kernel')
    proof=f'(Fast.checkpoint {proof} {name}e{k})' if k else f'{name}e0'
   lines.append(f'theorem {name} : {ty} := Fast.countEnd_sound {w} {m} {name}p0 {name}p{k+1} {v} {proof} (by decide +kernel)')
   return '\n'.join(lines),len(mv)
  return f'def {name}d : List ℕ := [{data}]\ntheorem {name} : {ty} := Fast.countOK_sound {w} {m} {src} {dst} {name}d {v} (by decide +kernel)',len(mv)
 return f'def {name}d : List ℕ := [{data}]\ntheorem {name} : {ty} := {proof} {src} {dst} {name}d (by decide +kernel)',len(mv)
