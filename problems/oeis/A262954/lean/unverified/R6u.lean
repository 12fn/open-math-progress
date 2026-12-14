import R6t
open OMA.S_oeis_a262954
namespace A262954
namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}


theorem final_exponent {B l : ℕ} (hl : 0 < l) (hj : 100*l ≤ J) (hw : 4*J+73 ≤ w)
    (hb : (4*J+73)*w ≤ B) (hb' : B < (4*J+73)*(w+1)) :
    (B-(J-2)*w)*(4*l) ≤ (B-1)*(3*l+1) := by
  have h₁ := Nat.mul_le_mul_left l (shell_size hw hb').1
  have h₂ := Nat.mul_le_mul_right w hj
  have h₃ : l ≤ l*w := by simpa using Nat.mul_le_mul_left l (show 1 ≤ w by omega)
  have h₄ : J*w ≤ B := by nlinarith only [hb]
  have h₅ : 2*w ≤ J*w := Nat.mul_le_mul_right _ (by omega)
  have h₆ : (J-2)*w ≤ B := (Nat.mul_le_mul_right w (Nat.sub_le J 2)).trans h₄
  have h₇ := Nat.sub_add_cancel h₆
  have h₈ : 1 ≤ B := by omega
  have h₉ := Nat.sub_add_cancel h₈
  have hg : (J-2)*w + 2*w = J*w := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  nlinarith only [h₁,h₂,h₃,hb,hl,congrArg (· * l) h₇,congrArg (· * l) h₉,h₉,congrArg (· * l) hg]

end
end Loss

namespace Loss
open Finset Local Sift Moment DivSum
open Repeat (support split_root bad_sum multiple_sum tail_clear6)
open Shield (completed)
open scoped Classical
noncomputable section
variable {J K N H b T w : ℕ}

theorem exceptional (l : ℕ) (hpos : 0 < l) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (exceptions X).card^(4*l) ≤ X^(3*l+1) := by
  let J := 1000000000*l
  have hj : 1000000000 ≤ J := by unfold J; omega
  obtain ⟨T,hT,ht⟩ : ∃ T : ℕ, Mesh.tax ((4*J+74+1+1)*(J+19)+1) ≤ T ∧ (4*J+73) ≤ T :=
    ⟨_,le_max_left _ _,le_max_right _ _⟩
  refine ⟨2^((4*J+73)*(2*T)),?_⟩
  intro X hx
  let B := Nat.log 2 X+1
  let w := B/(4*J+73)
  have hl : (4*J+73)*(2*T) ≤ B := (Nat.le_log_of_pow_le (by decide) hx).trans
    (Nat.le_succ _)
  have hw : 2*T ≤ w := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  have hb : (4*J+73)*w ≤ B := Nat.mul_div_le _ _
  have hb' : B < (4*J+73)*(w+1) := Nat.lt_mul_div_succ _ (by omega)
  have h₁ : X < 2^B := Nat.lt_pow_succ_log_self (by decide) _
  have hp := all_shells hj hT ht hw hb hb' h₁
  have hh : 2^(B-1) ≤ X := by
    unfold B
    rw [Nat.add_sub_cancel]
    exact Nat.pow_log_le_self _ (lt_of_lt_of_le (by positivity) hx).ne'
  apply (Nat.pow_le_pow_left hp (4*l)).trans
  apply le_trans _ (Nat.pow_le_pow_left hh (3*l+1))
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (final_exponent hpos (by unfold J; omega : 100*l ≤ J) (by omega) hb hb')
end
end Loss


end A262954
