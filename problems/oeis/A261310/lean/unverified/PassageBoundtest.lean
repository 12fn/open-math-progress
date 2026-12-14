import ThirdOrder
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {k U S G : ℕ}

namespace Passage
theorem term_bound {x y : ℕ} (hu : u ≤ U) (hv : v ≤ U) (hw : w ≤ U)
    (hx : x ≤ S) (hy : y ≤ S) : u*v*w*x*y ≤ U^3*S^2 := by
  rw [pow_succ,sq,sq,←mul_assoc _ S S]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw) hx) hy

theorem tail_bound {D : ℕ} (hu : u ≤ U) (hw : w ≤ U) (hs : s ≤ S) (ht : t ≤ S) :
    s*t*(w*d+u*D) ≤ S^2*U*(d+D) := by
  rw [mul_assoc (S^2),mul_add U,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul hs ht)
    (Nat.add_le_add (Nat.mul_le_mul_right _ hw) (Nat.mul_le_mul_right _ hu))

theorem factor_bound {p m a : ℕ} (hp : G ≤ p) (ha : G ≤ a) (hs : s ≤ S)
    (hh : d*a ≤ m*s) : G^2*d ≤ m*p*S := by
  calc
    _ = d*G*G := by ring
    _ ≤ d*a*p := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hp
    _ ≤ m*S*p := Nat.mul_le_mul_right _ (hh.trans (Nat.mul_le_mul_left _ hs))
    _ = _ := mul_right_comm _ _ _

end Passage

namespace Cycle
variable (h : Cycle b n)
include h

theorem turn_diff (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n)
    (hneq : turnLeft i j k ≠ turnRight i j k)
    (hu : hQuot i+1 ≤ U) (hv : hQuot j+1 ≤ U) (hw : hQuot k ≤ U)
    (hs : hSlack i j ≤ S) (ht : hSlack j k ≤ S) :
    g j ≤ U^3*S^2+S^2*U*(detGap i j+detGap j k) := by
  have hx := h.third_order hi hij hjk hn
  rcases lt_or_gt_of_ne hneq with hh|hh
  · have hh' := Passage.coarse hx hh
    apply (Nat.le_of_add_right_le hh').trans
    exact Nat.add_le_add (Passage.term_bound hu hw hv
      ((h.gap_slack (hi.trans hij) hjk hn.le).trans ht) hs)
      (Passage.tail_bound hu hw hs ht)
  have hh' := Passage.coarse hx.symm hh
  apply (Nat.le_of_add_right_le hh').trans
  apply le_add_right
  exact Passage.term_bound hu hw (by omega) ((h.gap_slack hi hij (hjk.trans hn).le).trans hs) ht

theorem turn_scaled (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n)
    (hl : G ≤ g i) (hm : G ≤ g j) (hr : G ≤ g k)
    (hs : hSlack i j ≤ S) (ht : hSlack j k ≤ S) :
    G^2*(detGap i j+detGap j k) ≤ 2*X j*S := by
  have h₁ := Passage.factor_bound hm hl hs
    (Nat.le_of_add_right_le (h.det_slack hi hij (hjk.trans hn)).1.le)
  have h₂ := Passage.factor_bound hm hr ht
    (Nat.le_of_add_right_le (h.det_slack (hi.trans hij) hjk hn).2.le)
  rw [denom_eq j]
  linarith only [h₁,h₂]
end Cycle
end ZeroSpacing

