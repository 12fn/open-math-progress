"""Write closed terms for Lean. All arithmetic tables and certificates are checked there."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent))
from check import field
for q in [2,3,4,5,7,8,9,11,13]:
    head,p,l=(root.parent/'certificates'/f'{q}.txt').read_text().splitlines()
    _,k,f=map(int,head.split())
    p=list(map(int,p.split()))
    l=list(map(int,l.split()))
    M,A,I,D=field(q,f)
    l=[l[m*q+D[b]] for m in range(q) for b in range(q)] + l[q*q:]
    if q in [4,8,9]:
        base=f'''
def K := Fin {q}
def coord (x : K) : ℕ := (x : Fin {q}).val
instance : DecidableEq K := inferInstanceAs (DecidableEq (Fin {q}))
instance : Fintype K := inferInstanceAs (Fintype (Fin {q}))
instance : Zero K := ⟨(0 : Fin {q})⟩
instance : One K := ⟨(1 : Fin {q})⟩
def lookup (xs : List (Fin {q})) (i : ℕ) : K := xs.getD i 0
instance : Add K := ⟨fun x y => lookup {sum(A,[])} (coord x * {q} + coord y)⟩
instance : Mul K := ⟨fun x y => lookup {sum(M,[])} (coord x * {q} + coord y)⟩
instance : Neg K := ⟨fun x => lookup {D} (coord x)⟩
instance : Inv K := ⟨fun x => lookup {I} (coord x)⟩
instance field : Field K := by
  apply Field.ofMinimalAxioms K
  all_goals decide +kernel
def enum : List K := List.finRange {q}
theorem order : Fintype.card K = {q} := by
  exact Fintype.card_fin {q}
#print axioms Plane.Q{q}.field
'''
    else:
        base=f'''
instance prime : Fact (Nat.Prime {q}) := ⟨by decide +kernel⟩
abbrev K := ZMod {q}
def enum : List K := {list(range(q))}
def coord (x : K) := x.val
'''
    (root/f'Q{q}.lean').write_text(f'''import Small
import Mathlib.Algebra.Field.MinimalAxioms
namespace Plane.Q{q}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
{base}
def index : S K → ℕ
  | .inl (x,y) => coord x * {q} + coord y
  | .inr (some a) => {q*q} + coord a
  | .inr none => {q*q+q}
def pts : List (Fin {k}) := {p}
def lns : List (Fin {k}) := {l}
def colour : S K ⊕ S K → Fin {k}
  | .inl v => pts.getD (index v) 0
  | .inr v => lns.getD (index v) 0
theorem upper : HasNL (@adj K _) {k} := by
  apply certified enum _ colour
  all_goals decide +kernel
#print axioms Plane.Q{q}.upper
end Plane.Q{q}
''')
