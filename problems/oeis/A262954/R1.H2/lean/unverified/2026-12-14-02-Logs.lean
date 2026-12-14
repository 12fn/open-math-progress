import Slice
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem tilt_eq (hp : p ∈ primesTo Q) (n : ℕ) :
    ((Local.b n p:ℚ):ℝ) = tilt p n := by
  obtain ⟨_,h₁,h₂⟩ := mem_primesTo.mp hp
  have he := b_succ h₁ h₂ n 0
  simp only [zero_add,pow_one,ratio_zero] at he
  rw [he,ratio,tilt,RootMoment.bias]
  push_cast
  rw [sub_div,pow_one,pow_one]

theorem plain_factor (hp : p ∈ primesTo Q) (hd : ¬p ∣ 8*n+1) (hk : 1 ≤ k) :
    (factor n p k:ℝ) = 1+tilt p n := by
  obtain ⟨h₀,h₁,h₂⟩ := mem_primesTo.mp hp
  induction k,hk using Nat.le_induction with
  | base =>
    rw [factor_succ,factor_zero,pow_one]
    push_cast
    rw [tilt_eq hp]
  | succ k hk ih =>
    have he := unique_lift h₁ h₂ hd (dvd_pow_self p (by omega : k≠0)) (pow_pos h₁.pos k)
    have ha : ratio n p (k+1)=ratio n p k/p := by
      rw [ratio,ratio,pow_succ,he,pow_succ,div_div]
    rw [factor_succ,b_succ h₁ h₂,ha,sub_self,mul_zero,add_zero,ih]

theorem log_floor (h : -1/2 ≤ x) : x-2*x^2 ≤ Real.log (1+x) := by
  have h₀ : 0<1+x := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr h₀)
  rw [Real.log_inv] at he
  apply le_trans _ (by linarith only [he] : 1-(1+x)⁻¹ ≤ Real.log (1+x))
  field_simp
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]

theorem log_bound (hp : p ∈ primesTo Q) (hl : 8 ≤ p) (hk : 1 ≤ k) (n : ℕ) :
    tilt p n - 32*entry p - (if p ∣ 8*n+1 then 16/(p:ℝ) else 0) ≤
      Real.log (factor n p k) := by
  have hl' : (8:ℝ) ≤ p := by exact_mod_cast hl
  have hv : (0:ℝ) < p := by linarith
  have he : 4/(p:ℝ) ≤ 1/2 := by rw [div_le_iff₀ hv];linarith
  have ht := tilt_le hp n
  have hs : (4/(p:ℝ))^2 = 16*entry p := by rw [entry,div_pow,div_pow];ring
  split
  · have hz : 1-4/(p:ℝ) ≤ factor n p k := by
      have ht := (factor_lower (mem_primesTo.mp hp).2.1 n k).2
      have hx : (((1-4/(p:ℚ)):ℚ):ℝ) ≤ (factor n p k:ℝ) := Rat.cast_le.mpr ht
      push_cast at hx
      exact hx
    apply le_trans _ (Real.log_le_log (by linarith) hz)
    have hu := log_floor (by linarith : -1/2 ≤ -(4/(p:ℝ)))
    rw [neg_sq,hs,← sub_eq_add_neg] at hu
    linarith only [hu,(abs_le.mp ht).2,show 16/(p:ℝ)=4*(4/(p:ℝ)) by ring,show 0 ≤ 4/(p:ℝ) by positivity]
  · rename_i hd
    have h := log_floor (by linarith [(abs_le.mp ht).1] : -1/2 ≤ tilt p n)
    have h' := (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans_eq hs
    rw [sq_abs] at h'
    rw [plain_factor hp hd hk]
    linarith

theorem size_factors (h : n<2^b) : (8*n+1).primeFactors.card ≤ b+3 := by
  have hh : (∏ _p ∈ (8*n+1).primeFactors, 2) ≤ ∏ p ∈ (8*n+1).primeFactors, p :=
    prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
  rw [prod_const] at hh
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  rw [pow_add]
  exact hh.trans ((Nat.le_of_dvd (by omega : 0<8*n+1) (Nat.prod_primeFactors_dvd _)).trans (by omega))

end
end A262954.Typical
