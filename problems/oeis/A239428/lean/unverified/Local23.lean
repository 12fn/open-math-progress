import Local22
namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge
open Real (log)

theorem telescope {K : ℕ} (hk : 1 ≤ K) :
    ∏ p ∈ Icc 2 K, (1 - (p:ℝ)⁻¹ ^ 2) = ((K:ℝ)+1)/(2*K) := by
  induction K, hk using Nat.le_induction with
  | base => norm_num
  | succ K h ih =>
    rw [prod_Icc_succ_top (by omega),ih,Nat.cast_succ]
    have hh : (0:ℝ) < K := by exact_mod_cast h
    field_simp
    ring

theorem factor_lower {K : ℕ} (hk : 8 ≤ K) :
    factor 8 ≤ 16 * (1+10 * log K)^2 * factor K := by
  let P := primes 8 K
  have hp : P ⊆ Icc 2 K := by
    intro p h
    obtain ⟨_,h₁,h₂⟩ := prime_info.mp h
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  have hs : 1/2 ≤ ∏ p ∈ P, (1 - (p:ℝ)⁻¹ ^ 2) := by
    apply le_trans _ (prod_le_prod_of_subset_of_le_one hp _ _)
    · rw [telescope (by omega)]
      have h : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      rw [le_div_iff₀ (by positivity : 0 < 2*(K:ℝ))]
      linarith
    · intro i hi
      have h : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by have := mem_Icc.mp hi;omega)
      exact sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h))
    · intro i _ _
      exact sub_le_self _ (sq_nonneg _)
  have he : (∏ p ∈ P, (1 - (p:ℝ)⁻¹ ^ 2))^2 =
      (∏ p ∈ P, (1+recip p))^2 * (∏ p ∈ P, euler p) := by
    rw [← prod_pow,← prod_pow,← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    unfold recip euler
    ring
  have hf : factor K = (∏ p ∈ P, euler p) * factor 8 :=
    (prod_sdiff (primesLE_mono hk) (f := euler)).symm
  have h₀ : 0 ≤ ∏ p ∈ P, (1+recip p) :=
    prod_nonneg (by intros;unfold recip; positivity)
  have h₁ : 0 ≤ ∏ p ∈ P, euler p :=
    prod_nonneg fun _ h => (euler_pos (prime_info.mp h).1).le
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hs 2
  rw [he] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h₀ (recip_bound hk) 2) h₁)
  rw [hf]
  linarith only [mul_le_mul_of_nonneg_right h₃ (factor_pos 8).le]

theorem explicit_edges {K Y n : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ n+3)
    (hl : 8 * Nat.log 2 (discriminant (n+2)) ≤ K) :
    ((like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)) *
      (factor 8 * log Y ^ 2) ≤ 512*(n+3)*(1+10*log K)^2 := by
  have hu := uniform_edges hk hy ht hl
  by_cases h : 0 ≤ (like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)
  · linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (1+10*log K)),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (factor_lower hk)
        (sq_nonneg (log Y))) h]
  · have := factor_pos 8
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans (by positivity)
end A239428.Sift
