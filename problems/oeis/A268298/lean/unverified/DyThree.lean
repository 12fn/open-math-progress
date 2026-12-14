import DyValue
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_three_bound {p D P j : ℕ} (hD : D=2^j) (hl : 4*D < p) (hu : p+1 < 12*D)
    (he : P = 3*(p*(4*D))) :
    subtotal P 3 (j+2) ≤ 2*mag P (3*D) + mag P (6*D) := by
  have hd : 0 < D := by rw [hD];positivity
  have hm : P = (3*D)*(4*p) := by rw [he];ring
  have hh := subtotal_le (r:=j) (v:=3) (P:=P) (by decide)
    (by rw [← hD,hm];exact dvd_mul_right _ _) (by rw [← hD,hm];nlinarith)
  rw [← hD] at hh
  rw [subtotal_cut (by omega : j+1≤j+2)]
  · rw [subtotal,sum_range_succ,pow_succ,← hD,show 3*(D*2)=6*D by ring]
    exact Nat.add_le_add_right hh _
  rw [pow_succ,← hD,he]
  have ht := Nat.mul_lt_mul_of_pos_right (show p < 2*(3*(D*2))-1 by omega) (by omega : 0<12*D)
  nlinarith

lemma dy_three_lower {P D j : ℕ} (hD : D=2^j) :
    mag P 3 + mag P (6*D) ≤ subtotal P 3 (j+2) := by
  rw [subtotal_tail]
  have hh := subtotal_ge (P:=P) (v:=2*3) (by omega : j ≤ j+1)
  rw [← hD] at hh
  exact Nat.add_le_add_left hh _

