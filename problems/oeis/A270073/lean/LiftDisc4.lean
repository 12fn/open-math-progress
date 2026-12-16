import LiftFinal4
namespace FourSquareRefinement.ModLift
variable {p : ℕ} {x y z w t : ℤ} {r s : ZMod p}

lemma disc_eq (h : r^2+s^2= -1) :
    (1+2*(s^2-r^2))^2+16*r^2*s^2=1-8*r^2 := by
  linear_combination 4*(r^2+s^2)*h

lemma nonsingular (hp : p.Prime) (h₃ : p%4=3) (hl : 3<p) (h : r^2+s^2= -1) :
    (1+2*(s^2-r^2))^2+16*r^2*s^2≠0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [disc_eq h]
  intro he
  have hq : s^2+(3*r)^2=0 := by linear_combination h-he
  have hh := (Circle.anis h₃ hq).2
  have ht : (3:ZMod p)≠0 := by
    have ha : ¬p ∣ 3 := fun hd => hl.not_ge (Nat.le_of_dvd (by decide) hd)
    simpa using (mt (ZMod.natCast_eq_zero_iff 3 p).mp ha)
  simp [(mul_eq_zero.mp hh).resolve_left ht] at he

end FourSquareRefinement.ModLift
