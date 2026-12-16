import RateGap
open Finset OMA.S_oeis_a268298
namespace A268298


lemma rate_twelve (D k : ℕ) :
    (12*D).choose k * 1^D ≤ 2*(2^12)^D := by
  rw [one_pow,mul_one,← pow_mul]
  by_cases hk : k ≤ 12*D
  · have h := wt_upper 1 1 hk
    simp only [one_pow,mul_one,show (1:ℕ)+1=2 by decide] at h
    omega
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  omega

lemma rate_middle {d D p : ℕ} (hd : d=5 ∨ d=8) (hD : 64 ≤ D) (hp : p+1=d*D) :
    5*(12*D).choose (p-1) < (3*p).choose (4*D-1) ∧
    5*(2*p).choose (6*D-1) < (3*p).choose (4*D-1) ∧
    5*(4*p).choose (3*D-1) < (3*p).choose (4*D-1) := by
  have ha : 0 < 4 := by decide
  have hb : 2*4 ≤ 3*d := by omega
  have hu : 3*d ≤ 6*4 := by omega
  have hh : 3*p=3*d*D-3 := by rw [mul_assoc,← hp];omega
  have hf : 2*p ≤ (2*d)*D := by rw [mul_assoc,← hp];omega
  have hg : 4*p ≤ (4*d)*D := by rw [mul_assoc,← hp];omega
  rw [hh]
  refine ⟨rate_five ha hb hu hD le_rfl (by decide) (rate_twelve _ _) ?_,
    rate_five ha hb hu hD le_rfl (rate_den_pos (by decide) (by omega))
      (rate_upper_two (by decide : 0<6) (by omega) (by omega) hf) ?_,
    rate_five ha hb hu hD le_rfl (rate_den_pos (by decide) (by omega))
      (rate_upper_two (by decide : 0<3) (by omega) (by omega) hg) ?_⟩ <;>
    rcases hd with rfl|rfl <;> decide +kernel

lemma rate_eleven {D p : ℕ} (hD : 64 ≤ D) (hp : p+1=11*D) :
    5*(3*p).choose (4*D-1) < (2*p).choose (6*D-1) := by
  rw [show 2*p=22*D-2 by omega]
  exact rate_five (by decide) (by decide) (by decide) hD (by decide)
    (rate_den_pos (by decide) (by decide))
    (rate_upper_two (by decide : 0<4) (by decide) (by omega)
      (by omega : 3*p ≤ 33*D)) (by decide +kernel)

