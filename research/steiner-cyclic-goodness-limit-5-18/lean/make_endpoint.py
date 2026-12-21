"""Generate Lean applications of Pack.runRows. Run from the project root."""
import sys
sys.path.insert(0,'.')
from endpoints import positions,scheme
def args(a,b):
    if a is None:
        rs,ps=[],positions(b)
    else:
        rs,ps=scheme(a,b)
    return [(x-1,y-x+1-2*L,L) for x,y,L in rs+[(x,y,1) for x,y in ps]]

def aff(x,y):
    d=y-x
    assert d>=0 and x>=0
    return str(x) if d==0 else f'({d}*u+{x})'

def proof(b,large):
    r0=args(1 if large else None,b)
    r1=args(2 if large else None,b)
    s=f'(4*u+{b+4})' if large else str(b)
    name='class'+str(b) if large else 'small'+str(b)
    print(f'''
theorem {name} {'(u : ℕ)' if large else ''} (eq : v = 2*(N+2*{s})+1) (lo : k ≤ N+1) :
    Pack v k (ending v N {s}) := by''')
    for i,(r,t) in enumerate(zip(r0,r1)):
        a,d,l=[aff(x,y) for x,y in zip(r,t)]
        print(f'  have p{i} := Pack.runRows (X := {a}) (D := {d}) (L := {l}) eq lo (by omega) (by omega)')
    q='p0'
    for i in range(1,len(r0)):q=f'({q}.plus p{i})'
    print(f'''  have res := {q}
  refine Pack.change res ?_
  intro w
  unfold ending run
  rw [RP w {s}]''')
    if b>=2:
        print(f'''  have h := hook eq (by omega) w
  rw [show 2*{s}-1 = {aff(2*(b+4)-1,2*(b+8)-1) if large else 2*b-1} by omega] at h
  ring_nf at h ⊢
  simp only [P_zero,P_one,R_zero] at *
  linarith only [h]''')
    else: print('''  ring_nf
  simp only [P_zero,P_one,R_zero]
  ring''')

print('''import Runs
namespace Cyclic
variable {v k N : ℕ}

theorem Pack.change {F G : Inventory} (p : Pack v k F) (e : ∀ w, F w = G w) : Pack v k G :=
  (funext e : F = G) ▸ p

def ending (v N s : ℕ) : Inventory :=
  fun w => R w s + R (flat v N w) (2*s)''')
for b in range(1,4): proof(b,False)
for b in range(4): proof(b,True)
print('''
theorem endpoints (s : ℕ) (pos : 1 ≤ s) (eq : v = 2*(N+2*s)+1) (lo : k ≤ N+1) :
    Pack v k (ending v N s) := by
  have h : s=1 ∨ s=2 ∨ s=3 ∨ s=4*(s/4-1)+4 ∨ s=4*(s/4-1)+5 ∨
      s=4*(s/4-1)+6 ∨ s=4*(s/4-1)+7 := by omega
  rcases h with h|h|h|h|h|h|h <;> rw [h] at eq ⊢
  · exact small1 eq lo
  · exact small2 eq lo
  · exact small3 eq lo
  · exact class0 _ eq lo
  · exact class1 _ eq lo
  · exact class2 _ eq lo
  · exact class3 _ eq lo

#print axioms endpoints
end Cyclic''')
