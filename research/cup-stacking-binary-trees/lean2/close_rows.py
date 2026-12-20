"""Convert reachable heights to proof terms. Only a small number of 7-step milestones
need to be named because an arbitrarily long run of 4-steps uses 'climb'."""
from pathlib import Path
import json
ch=json.load(open("chosen.json"))
bs,xs,ss=({r[1]:r[2] for r in ch['rows'] if r[0]==x} for x in range(3))
assert sorted(bs)==list(range(746,3621))
assert sorted(xs)==list(range(725,2701))

def begin(mods):
 return [''.join('import '+m+'\n' for m in mods)+'''namespace Cup.Rows
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000''']
def save(n,o):
 Path(n+'.lean').write_text('\n'.join(o)+'\nend Cup.Rows\n')
def rng(a,k,P,f):
 ty=f'∀ v, {a} ≤ v → v < {k} → {P} v'
 return f'theorem {f}{k} : {ty} := '
h='(by decide +kernel)'
o=begin(['Climb']+Path('records.list').read_text().split())
o.append(rng(746,746,'Flat','ff')+'rangeNil 746')
for w in sorted(bs):
 o.append(f'theorem flat{w} : Flat {w} := ⟨{bs[w]},{h},rowB{w}⟩')
 o.append(rng(746,w+1,'Flat','ff')+f'rangeSucc flat{w} ff{w}')
o.append('theorem bAll : FlatRange := ff3621')
o.append(rng(725,725,'DeepCol','cc')+'rangeNil 725')
save('BTable',o)
tables=['BTable']
for start in range(725,2701,260):
 o=begin([tables[-1]])
 for c in range(start,min(2701,start+260)):
  b=ch['top'][str(c)]
  d={xs[c]:(xs[c],f'rowX{c}_{xs[c]}')}
  def to(m):
   a,n=d[m]
   assert (m-a)%4==0 and a>=22 and m+c<3621
   if a==m:return n
   return f'(climb bAll (m := {a}) (c := {c}) {(m-a)//4} {h} {h} {h} {n})'
  for m in range(xs[c]+1,b+4):
   w=m+c
   if m-4 in d and bs.get(w,10000)<=m:
    d[m]=d[m-4]
   elif m-7 in d and ss.get(w,10000)<=m:
    n=f'hop{c}_{m}'
    o.append(f'theorem {n} : ZP {m} 1 {c} := ZP.shave (K := 6) {to(m-7)} {h} {h} rowS{w}')
    d[m]=m,n
  proof=' '.join(to(m) for m in range(b,b+4))
  o.append(f'theorem col{c} : DeepCol {c} := makeCol (b := {b}) {h} {h} {h} {proof}')
  o.append(rng(725,c+1,'DeepCol','cc')+f'rangeSucc col{c} cc{c}')
 tables.append(f'XTable{len(tables)-1}')
 save(tables[-1],o)
Path('tables.list').write_text(' '.join(tables)+'\n')
print('Last table',tables[-1])
