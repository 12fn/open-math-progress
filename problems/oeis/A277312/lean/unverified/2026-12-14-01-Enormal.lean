import Ecount
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma omega_moment (t : ℝ) (ht : |t| ≤ 1) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      (k.primeFactors.card:ℝ) * t ≤
        (t + t^2) * mass (Nat.primesLE (sizeR R)) + 10 * Real.log R + 1 := by
  apply (additive_regular (fun _ _ => t) (fun _ _ => (abs_le.mp ht).2)).imp_all
  intro R p _ _ h k hk he
  have hh := h k hk he
  rw [sum_const,nsmul_eq_mul] at hh
  have hd : drift R (fun _ => t) =
      (Real.exp t - 1) * mass (Nat.primesLE (sizeR R)) := by
    unfold drift mass
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    ring
  rw [hd] at hh
  have ht' := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
  linarith only [hh,mul_le_mul_of_nonneg_right ht' (mass_nonneg (Nat.primesLE (sizeR R)))]

lemma mass_compare {R p : ℕ} (hr : 1 ≤ R) (he : scale p = R) :
    let L := Real.log (Real.log p)
    (R:ℝ) ≤ L ∧ L - 2 ≤ mass (Nat.primesLE (sizeR R)) ∧
      mass (Nat.primesLE (sizeR R)) ≤ L + 14 := by
  let X := sizeR R
  have hp := scale_prime he hr
  have h2 := level_ge R
  have hx : 2*p ≤ X := by unfold X; rw [← he]; exact scale_le p
  have hp0 : 0 < p := by omega
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hlin : (R:ℝ) ≤ Real.log (Real.log p) := by
    have h1 := Real.log_le_log (by exact_mod_cast (show 0 < levelR R by omega) :
      0 < (levelR R:ℝ)) (Nat.cast_le.mpr hp.le)
    rw [levelR,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat] at h1
    have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
    have h3 : (2:ℝ)^(4*R) ≤ Real.log p := by
      rw [show 4*(R+1) = 4*R+4 by ring,pow_add] at h1
      linarith only [h1,mul_le_mul_of_nonneg_left (show 1/16 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
        (show 0 ≤ (2:ℝ)^(4*R) by positivity)]
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at h4
    push_cast at h4
    nlinarith [Real.log_two_gt_d9]
  have ht : Real.log X ≤ 64 * Real.log p := by
    have h' := scale_lt he hr
    have hh : 0 < sizeR (R-1) := by have := block_lower hr; omega
    have ha := Real.log_le_log (Nat.cast_pos.mpr hh : 0 < (sizeR (R-1):ℝ))
      (Nat.cast_le.mpr h'.le)
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at ha
    have hb := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ p by exact_mod_cast (show 2 ≤ p by omega))
    unfold X
    linarith only [adjacent_log hr,ha,hb]
  have hl : Real.log p ≤ Real.log X := Real.log_le_log (by positivity)
    (by exact_mod_cast (show p ≤ X by omega))
  refine ⟨hlin,?_,?_⟩
  · have hh : Real.log X ≤ Real.exp (2 + mass (Nat.primesLE X)) :=
      (OMA.TotientPrimePairs.primeEulerProduct_ge X).trans
        (fee_upper fun q hq => (Nat.mem_primesLE.mp hq).2)
    have h := Real.log_le_log hlp (hl.trans hh)
    rw [Real.log_exp] at h
    unfold X at h
    linarith
  · have h1 : 1 ≤ Real.log p := by
      have : (0:ℝ) ≤ Real.log (Real.log p) := (Nat.cast_nonneg _).trans hlin
      exact (Real.log_nonneg_iff hlp).mp this
    have hh := Real.log_le_log (by linarith : 0 < 1 + Real.log X)
      (show 1 + Real.log X ≤ 2^7 * Real.log p by linarith)
    rw [Real.log_mul (by positivity) hlp.ne',Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact (prime_mass_upper (by omega : 2 ≤ X)).trans (by linarith [Real.log_two_lt_d9])
#print axioms mass_compare
end OMA.A277312
