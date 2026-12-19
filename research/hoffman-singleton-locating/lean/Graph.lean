import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.BigOperators

namespace Hoffman

abbrev V := Fin 50

-- 5*x+y denotes (x,y) and 25+5*m+b denotes [m,b].
def incident (p l : ℕ) : Bool :=
  p % 5 == ((l / 5 % 5) * (p / 5) + l % 5) % 5

def adjacent (u v : V) : Bool :=
  let a := u.val
  let b := v.val
  if a < 25 then
    if b < 25 then
      a / 5 == b / 5 && ((a+1) % 5 == b % 5 || (b+1) % 5 == a % 5)
    else incident a b
  else
    if b < 25 then incident b a
    else a / 5 == b / 5 && ((a+2) % 5 == b % 5 || (b+2) % 5 == a % 5)

set_option maxHeartbeats 10000000 in
theorem symmCheck : ∀ u v : V, adjacent u v = adjacent v u := by
  decide +kernel

def H : SimpleGraph V where
  Adj u v := adjacent u v = true
  symm := ⟨fun u v h => (symmCheck u v).symm.trans h⟩
  loopless := ⟨by change ∀ u : V, ¬ adjacent u u = true; decide +kernel⟩

set_option maxHeartbeats 50000000 in
theorem twoSteps : ∀ u v : V, adjacent u v = false →
    ∃ w : V, adjacent u w = true ∧ adjacent v w = true := by
  decide +kernel

theorem common {u v : V} (h : ¬ H.Adj u v) :
    ∃ w, H.Adj u w ∧ H.Adj v w :=
  twoSteps u v (Bool.eq_false_iff.mpr h)

theorem dist_two {u v : V} (ne : u ≠ v) (h : ¬H.Adj u v) : H.dist u v = 2 := by
  obtain ⟨w, hu, hv⟩ := common h
  have hd : H.edist u v = 2 := SimpleGraph.edist_eq_two_iff.mpr
    ⟨ne, h, w, ⟨hu, hv⟩⟩
  simp [SimpleGraph.dist, hd]

end Hoffman
