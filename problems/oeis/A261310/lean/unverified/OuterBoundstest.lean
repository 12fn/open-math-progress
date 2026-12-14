import OuterTime
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {A z y L : ℕ}

theorem side_reduce (hy : y^2 ≤ 12*L)
    (h : L < 2^(15*A+8)*((z+1)*(2^42*y))) :
    L < 2^(30*A+104)*(z+1)^2 := by
  apply Nat.lt_of_mul_lt_mul_right (a:=L)
  rw [←sq]
  have hv := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
  apply hv.trans_le
  rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul]
  rw [show 30*A+104 = (15*A+8)*2+42*2+4 by omega,pow_add _ _ 4,
    pow_add _ _ (42*2)]
  have hh : y^2 ≤ 2^4*L := by omega
  calc
    _ ≤ _ := Nat.mul_le_mul_left (2^((15*A+8)*2))
      (Nat.mul_le_mul_left ((z+1)^2) (Nat.mul_le_mul_left (2^(42*2)) hh))
    _ = _ := by ring

namespace Cycle
variable (h : Cycle b n)
include h

theorem outer_square (hc : ¬(X n).Prime) (hs : S.card ≤ 3) (hw : 0 < w) :
    (logSide b)^2*w ≤ outerMass b n S w ∨
      X b < 2^(30*logSide b+104)*(outerMass b n S w+1)^2 := by
  refine or_iff_not_imp_left.mpr fun hl => ?_
  have hy : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X
    omega
  have hb := h.root112 hc
  have hh : trioTime b+1 ≤ 2^42*B b := by unfold trioTime;omega
  have hu := h.missed_duration hc hs
  have hd := Nat.mul_le_mul_right (trioTime b) (Nat.add_le_add_right
    (outer_number (S:=S) (b:=b) (n:=n) hw) 1)
  have hv := Nat.mul_le_mul_left (outerMass b n S w+1) hh
  apply side_reduce hy
  apply (h.outer_first hc hs (lt_of_not_ge hl)).trans_le
  apply Nat.mul_le_mul_left
  rw [Nat.mul_succ] at hv
  unfold T
  omega

theorem outer_linear (hc : ¬(X n).Prime) (hs : S.card ≤ 3) (hw : B b ≤ w)
    (hr : ∀ p ∈ S, p ≤ r) :
    (logSide b)^2*w ≤ outerMass b n S w ∨
    X b < 2^(15*logSide b+8)*(B b + 2^153*(r+1)*(outerMass b n S w+1)) := by
  refine or_iff_not_imp_left.mpr fun hl => ?_
  apply (h.outer_first hc hs (lt_of_not_ge hl)).trans_le
  apply Nat.mul_le_mul_left
  have hn := outer_number (S:=S) (b:=b) (n:=n) (show 0 < w from
    lt_of_lt_of_le (by have := h.root112 hc;omega) hw)
  have hh := h.outer_wait hc hs hw hr
  have hu := Nat.mul_le_mul_right r (Nat.mul_le_mul_left (2^152+1) (Nat.add_le_add_right hn 1))
  linarith only [hh,hu,show 0 ≤ r*(outerMass b n S w+1) from Nat.zero_le _,Nat.zero_le (outerMass b n S w)]

end Cycle
end ZeroSpacing


