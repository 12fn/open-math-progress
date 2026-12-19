# Generate Lean proof applications. All supplied numbers are checked data.
from itertools import permutations
def vec(xs):return '!['+', '.join(map(str,xs))+']'
def output(name,deps):
 global f
 f=open(name+'.lean','w')
 for d in deps:print('import '+d,file=f)
 put('namespace Rainbow\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000')
def put(s):print(s,file=f)
def end():put('end Rainbow');f.close()
def chk(name,W,P,U,A,L,X,Y):
 put(f'theorem {name}Guard : Guard {k} {W} {P} {X} := by decide +kernel')
 for c in range(q):
  put(f'theorem {name}C{c} : Check {W} {P} {U} {A} {L} {X} {Y} ({c} : D {k}) := by decide +kernel')
 put(f'theorem {name}Bound : Bound (k := {k}) {U} {A} {L} (level {W} {X}) (level {W} {Y}) := by')
 put(f'  apply check_sound (p := {P}) (by decide) {name}Guard\n  intro c; fin_cases c')
 for c in range(q):put(f'  · exact {name}C{c}')
for k,anchors in [(2,['444010','124210']),(3,['436251','635241','436211','362511','425321','665241','635211','526321'])]:
 q=k+3
 output('Roots'+str(k),['Bounds','Blob'])
 for i,r in enumerate(anchors):
  put(f'def root{k}{i} : State {k} := '+vec([('12034' if k==2 else '123456').index(c) for c in r]))
 ps=list(permutations(range(k)))
 for j,p in enumerate(ps):put(f'def perm{k}{j} : D {k} → D {k} := '+vec(list(p)+([2] if k==2 else [])+[i+3 for i in p]))
 put(f'def perms{k} := ['+', '.join(f'perm{k}{i}' for i in range(len(ps)))+']')
 put(f'theorem perms{k}Ok : ∀ g ∈ perms{k}, ∃ h, InverseAuto g h := by\n  intro g h; simp only [perms{k},List.mem_cons,List.not_mem_nil,or_false] at h\n  rcases h with '+'|'.join('rfl' for p in ps))
 for p in ps:
  inv=ps.index(tuple(p.index(i) for i in range(k)))
  put(f'  · exact ⟨perm{k}{inv},by decide +kernel⟩')
 put(f'def roots{k} := ['+', '.join(f'root{k}{i}' for i in range(len(anchors)))+']')
 put(f'def cut{k} := roots{k}.flatMap (orbit perms{k})')
 end()
 names=[]
 for i,r in enumerate(anchors):
  name=f'Anchor{k}{i}'
  names.append(name)
  output(name,['Roots'+str(k)])
  put(f'namespace {name}')
  W,P,U,A,M=(100,51,4,21,8) if k==2 else (19,6,1,6,10)
  for j in range(M):put(f'def x{j} := blob% "d{k}{i}{j}"')
  for j in range(M):
   y=j+1 if j+1<M else (0 if k==2 else 4)
   chk('test'+str(j),W,P,U,A,'[]',f'x{j}',f'x{y}')
  put(f'noncomputable def chart : Fin {M} → State {k} → ℕ := '+vec(f'level {W} x{j}' for j in range(M)))
  put(f'theorem result : AtRoot f{k} root{k}{i} := by\n  apply via{k} (f := chart)\n  · intro r; fin_cases r')
  for j in range(M):put(f'    · exact test{j}Bound')
  init=12 if k==2 else 0
  put(f'  · exact level_le root{k}{i} (w := {W}) (x := x0) (i := {init}) (by decide +kernel)')
  put(f'  · intro r; fin_cases r')
  for j in range(M):put(f'    · exact low_sound (s := rot root{k}{i}) (i := due{k} {j}) test{j}Guard (by decide +kernel)')
  put(f'end {name}')
  end()
 output(f'Large{k}',names)
 W,P,U,A=(100,15,7,37) if k==2 else (42,5,3,20)
 put(f'def out{k} := blob% "outside{k}"')
 chk(f'out{k}',W,P,U,A,f'cut{k}',f'out{k}',f'out{k}')
 put(f'theorem large{k} {{t w : ℕ}} (ht : 4 ≤ t) (h : Trace {k} t w) : f{k} t ≤ w := by')
 put(f'  apply lowerLarge out{k}Bound (@outside{k}) _ ht h\n  intro x hx\n  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hx\n  apply orbit_ok perms{k}Ok _ x hm')
 put(f'  simp only [roots{k},List.mem_cons,List.not_mem_nil,or_false] at hs\n  rcases hs with '+'|'.join('rfl' for _ in anchors))
 for name in names:put(f'  · exact {name}.result')
 end()
