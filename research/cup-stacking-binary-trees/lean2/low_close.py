"""Close all columns 102 to 724. Emit proof terms for the selected paths."""
import json
from pathlib import Path
ch=json.load(open('selected.json'))
bs={r[1]:r[2] for r in ch['rows'] if r[0]==0}
h='(by decide +kernel)'
def begin(mods):
 return [''.join('import '+m+'\n' for m in mods)+'''namespace Cup.Rows
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000''']
def save(n,o):
 Path(n+'.lean').write_text('\n'.join(o)+'\nend Cup.Rows\n')
def rng(a,k,P,f):
 return f'theorem {f}{k} : ∀ v, {a} ≤ v → v < {k} → {P} v := '
o=begin(['Span']+Path('flex.list').read_text().split())
o.append(rng(190,190,'Flat','lf')+'rangeNil 190')
for w in range(190,746):
 o.append(f'theorem lowFlat{w} : Flat {w} := ⟨{bs[w]},{h},lowB{w}⟩')
 o.append(rng(190,w+1,'Flat','lf')+f'rangeSucc lowFlat{w} lf{w}')
o.append('theorem lowFlatAll : LowFlat := lf746')
o.append(rng(102,102,'LowCol','lc')+'rangeNil 102')
save('LTable',o)
tables=['LTable']
for start in range(102,725,125):
 o=begin([tables[-1]]+(Path('short.list').read_text().split() if start==102 else []))
 for c in range(start,min(start+125,725)):
  def step(a,m,p):
   if a==m:return p
   assert 22<=a<m and (m-a)%4==0 and 190<=a+4+c and m+c<3621
   return f'(span lowFlatAll (m := {a}) (c := {c}) {(m-a)//4} {h} {h} {h} {p})'
  b=(c+6)//3
  done=set();ends=[]
  for i,path in enumerate(ch['cols'][str(c)]):
   a,k,proof=path[0]
   assert k==1
   if proof.startswith('lowX'):proof+='.weaken'
   for m,k,y in path[1:]:
    if y=='run':continue
    n=f'raise{c}_{m}'
    if n not in done:
     o.append(f'theorem {n} : Z {m} 1 {c} := Z.shave (K := {k}) {step(a,m-k-1,proof)} {h} {h} {y}')
     done.add(n)
    a=m;proof=n
   assert b+i==path[-1][0]
   ends.append(step(a,b+i,proof))
  o.append(f'theorem lowCol{c} : LowCol {c} := coverCol (b := {b}) {h} {h} {h} ' + ' '.join(ends))
  o.append(rng(102,c+1,'LowCol','lc')+f'rangeSucc lowCol{c} lc{c}')
 tables.append(f'LowTable{len(tables)-1}')
 save(tables[-1],o)
Path('lowtables.list').write_text(' '.join(tables)+'\n')
print('Last table',tables[-1])
