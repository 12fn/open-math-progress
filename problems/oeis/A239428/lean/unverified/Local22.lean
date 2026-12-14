import Local21
namespace A239428.Sift
open Nat hiding log
open Finset
open Real (log)
noncomputable def recip (p : ℕ) := (p:ℝ)⁻¹

theorem mass_harmonic {K : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    total recip P K ≤ 1 + 10 * log K := by
  have hi : Set.InjOn modulus (small P K) := by
    intro D hd E he hh
    have h₁ := mem_powerset.mp (mem_filter.mp hd).1
    have h₂ := mem_powerset.mp (mem_filter.mp he).1
    have hh' := congrArg Nat.primeFactors hh
    unfold modulus at hh'
    rwa [primeFactors_prod (fun p h => hp p (h₁ h)),primeFactors_prod (fun p h => hp p (h₂ h))] at hh'
  have hs : (small P K).image modulus ⊆ Icc 1 (K^10) := by
    intro i h
    obtain ⟨D,hd,rfl⟩ := mem_image.mp h
    have hd' := mem_powerset.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨modulus_pos (fun p h => hp p (hd' h)),(mem_filter.mp hd).2⟩
  calc
    _ = ∑ i ∈ (small P K).image modulus, (i:ℝ)⁻¹ := by
      rw [sum_image hi]
      simp [total,mass,recip,modulus]
    _ ≤ ∑ i ∈ Icc 1 (K^10), (i:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = (harmonic (K^10) : ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := by
      have h := harmonic_le_one_add_log (K^10)
      rw [Nat.cast_pow,Real.log_pow] at h
      norm_num at h
      exact h

theorem recip_bound {K : ℕ} (hk : 8 ≤ K) :
    ∏ p ∈ primes 8 K, (1+recip p) ≤ 2*(1+10*log K) := by
  let P := primes 8 K
  let F := ∏ p ∈ P, (1+recip p)
  have hp : ∀ p ∈ P, 5 ≤ p := by
    intro p h
    have := (prime_info.mp h).2.1
    omega
  have hr (p) (h : p ∈ P) : 0 < recip p := by
    have := hp p h
    unfold recip
    positivity
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (hr p h).le
  have hl : 0 < log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hv : 10 * log K * F ≤
      (∑ D ∈ P.powerset, mass recip D * log (modulus D)) +
        10 * log K * total recip P K := by
    have hh : F = ∑ D ∈ P.powerset, mass recip D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass recip D := prod_nonneg fun p h =>
      (hr p (mem_powerset.mp hd h)).le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hK : 0 < K := by omega
      have hb := Real.log_le_log (show 0 < (↑(K^10 : ℕ):ℝ) by positivity)
        (show (↑(K^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum recip P (fun p h => ⟨hr p h,hp p h⟩)] at hv
  have hc : (∑ p ∈ P, (recip p / (1+recip p)) * log p) ≤ 2*log K := by
    refine le_trans ?_ (prime_log_bound K (by omega))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show P ⊆ K.primesLE from sdiff_subset)
      (f := fun p : ℕ => log p / (p:ℝ))
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
    apply sum_le_sum
    intro p h
    rw [div_eq_mul_inv (log p),mul_comm (log p)]
    exact mul_le_mul_of_nonneg_right (div_le_self (hr p h).le
      (le_add_of_nonneg_right (hr p h).le)) (Real.log_natCast_nonneg p)
  have hh := mul_le_mul_of_nonneg_left hc hF
  have ht := mass_harmonic (K := K) (P := P) (fun _ h => (prime_info.mp h).1)
  change F ≤ _
  apply le_of_mul_le_mul_left _ hl
  unfold F at *
  linarith only [hv,hh,mul_le_mul_of_nonneg_left ht hl.le,
    mul_nonneg hl.le (show 0 ≤ ∏ p ∈ P, (1+recip p) from hF)]
end A239428.Sift
