import G1_2
import G2_4
import G1_4
import G2_6
import G1_5
import G2_7
import G3_6

namespace Fullerene

-- The shortest proof requires only G1_2 and G2_4.
theorem not_additive : ¬ Additivity := by
  intro h
  have e := h 1 1 2 2 14 14 28 (by decide) (by decide) (by decide) (by decide)
    G1_2.result G1_2.result G2_4.result
  omega

-- Distinct slopes.
theorem distinct :
    Diameter (goldberg 1 2) 14 ∧ Diameter (goldberg 1 4) 25 ∧
    Diameter (goldberg 2 6) 39 ∧ 39 ≠ 14+25+1 :=
  ⟨G1_2.result,G1_4.result,G2_6.result,by decide⟩

-- Distinct slopes and a total with nonintegral ratio.
theorem nonmultiple :
    Diameter (goldberg 1 2) 14 ∧ Diameter (goldberg 1 5) 31 ∧
    Diameter (goldberg 2 7) 45 ∧ 45 ≠ 14+31+1 :=
  ⟨G1_2.result,G1_5.result,G2_7.result,by decide⟩

theorem unique {g : Graph} {a b : Nat} (ha : Diameter g a) (hb : Diameter g b) :
    a = b := by
  have le {r t : Nat} (l : Diameter g r) (u : Diameter g t) : r ≤ t := by
    obtain ⟨x,y,hx,hy,h⟩ := l.2
    obtain ⟨k,hk,w⟩ := u.1 x hx y hy
    exact Nat.le_trans (h k w) hk
  exact Nat.le_antisymm (le ha hb) (le hb ha)

theorem figure4 : ¬ Diameter (goldberg 3 6) 42 := by
  intro h
  have := unique h G3_6.result
  omega

end Fullerene
#print axioms Fullerene.not_additive
#print axioms Fullerene.distinct
#print axioms Fullerene.nonmultiple
#print axioms Fullerene.figure4
