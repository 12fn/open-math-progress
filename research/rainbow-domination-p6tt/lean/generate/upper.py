"""Restore inner boundary states for explicit optimal walks."""
from itertools import product
def vec(x):return '!['+','.join(map(str,x))+']'
def hue(x):return x+1 if x<k else 0
def line(x,y,z):
 return (x<3 or hue(y)==x-2) and (hue(y) or all(((hue(x)!=i+1 and hue(z)!=i+1)==(y==i+3)) for i in range(k)))
def inner(s,b,c):
 s=list(map(int,s)); b=list(map(int,b))
 links=[[(i,j) for i,j in product(range(k+3),repeat=2) if line(a,d,j) and line(i,j,d)] for a,d in zip(s,b)]
 def rec(v):
  if len(v)==7:
   if v[0]==v[-1] and sum(x<k for x in b+v[:6])==int(c):yield v[:6]
   return
  for i,j in links[len(v)-1]:
   if i==v[-1]:yield from rec(v+[j])
 for a in range(k+3):
  for v in rec([a]):return v
 raise ValueError((s,b,c))
print('import Pump\nnamespace Rainbow\nset_option maxHeartbeats 5000000')
for k in (2,3):
 p,c=(8,42) if k==2 else (6,36)
 data=open('w'+str(k)).read()
 paths={}; loops={}
 for line1 in data.splitlines():
  a,t,s,*rest=line1.split()
  if a=='P':loops[s]=rest
  elif 2<=int(t)<4+p:paths[int(t)]=(s,rest)
 def emit(name,s,rest,loop):
  x=s;lst=[]
  for b,v in zip(rest[::2],rest[1::2]):
   lst.append('('+vec(b)+', '+vec(inner(x,b,v))+')')
   x=b
  print(f'def seq{name} : Steps {k} := [\n  '+',\n  '.join(lst)+']')
  y=vec(s) if loop else '(rot '+vec(s)+')'
  t=len(lst);w=sum(map(int,rest[1::2]))
  print(f'theorem walk{name} : Walk (k := {k}) {t} {vec(s)} {y} {w} :=\n  witness seq{name} (by decide +kernel) rfl (by decide +kernel)')
 for s,r in loops.items():emit('Loop'+str(k)+s,s,r,True)
 for t in range(2,4+p):
  s,r=paths[t]
  emit('Base'+str(k)+'t'+str(t),s,r,False)
 print(f'theorem upper{k} {{t : ℕ}} (ht : 2 ≤ t) : Trace {k} t (f{k} t) := by')
 for t in [2,3]:
  print(f'  by_cases h{t} : t = {t}\n  · subst t; exact ⟨_,walkBase{k}t{t}⟩')
 print(f'  have g : Repeatable {k} t (f{k} t) {p} {c} := by')
 print('    apply pump (by decide) _ _ (by omega)')
 print(f'    · intro i hi; unfold f{k}; split_ifs <;> omega')
 print('    · intro i; fin_cases i')
 for t in range(4,4+p):
  s,r=paths[t]
  print(f'      · exact ⟨_,walkLoop{k}{s},walkBase{k}t{t}⟩')
 print('  obtain ⟨x,_,b⟩ := g\n  exact ⟨x,b⟩')
print('end Rainbow')
