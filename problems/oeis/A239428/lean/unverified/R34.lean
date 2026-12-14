import R33
namespace A239428.Translates
open A239428.Sift
open Triple (unitFactor base unit_pos base_pos)
open Finset
open Real (log)

noncomputable def v (s p : ℕ) := (s:ℝ)/((p:ℝ)-s)

theorem v_bounds {s p : ℕ} (hs : 1 ≤ s) (hp : 2*s < p) :
    0 < v s p ∧ v s p ≤ 1 := by
  have h : 2*(s:ℝ) < p := by exact_mod_cast hp
  have h' : (0:ℝ) < s := by exact_mod_cast hs
  unfold v
  exact ⟨div_pos h' (by linarith),
    (div_le_one (by linarith : (0:ℝ) < p-s)).mpr (by linarith)⟩

theorem bernoulli {s p : ℕ} (hp : 2*s < p) :
    1 ≤ (1+v s p) * unitFactor p ^ s := by
  have h : 2*(s:ℝ) < p := by exact_mod_cast hp
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h₀ : (0:ℝ) < p-s := by linarith
  have hu := inv_le_one_of_one_le₀ hp'
  have hh : 1-(s:ℝ)/p ≤ unitFactor p ^ s := by
    simpa [unitFactor,sub_eq_add_neg,div_eq_mul_inv] using
      one_add_mul_le_pow (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith) s
  have he : (1+v s p)*(1-(s:ℝ)/p)=1 := by
    unfold v
    have : (0:ℝ)<p := by linarith
    field_simp
    ring
  have hv : 0 ≤ v s p := by unfold v; positivity
  exact he.ge.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem euler {K Y s : ℕ} {P : Finset ℕ} (_hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : 1 ≤ s) (hd : 2*s ≤ K) (hP : P ⊆ primes K Y)
    (hc : 1/2 ≤ ∏ p ∈ primes K Y \ P, unitFactor p) :
    (base K * log Y)^s ≤ 2^s * ∏ p ∈ P, (1+v s p) := by
  have hp (p) (h : p ∈ P) : 2*s < p := hd.trans_lt (prime_info.mp (hP h)).2.1
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v s p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v_bounds hs (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v s p)) * (∏ p ∈ P, unitFactor p)^s := by
    rw [← prod_pow,← prod_mul_distrib]
    exact one_le_prod fun p h => bernoulli (hp p h)
  have h₂ := hc
  have h₃ := Triple.base_log Y (by omega)
  have ht : base Y = (∏ p ∈ primes K Y \ P, unitFactor p) *
      (∏ p ∈ P, unitFactor p) * base K := by
    rw [prod_sdiff hP]
    exact (prod_sdiff (Nat.primesLE_mono hy) (f := unitFactor)).symm
  have hu := base_pos K
  have hv : 0 ≤ ∏ p ∈ P, unitFactor p :=
    prod_nonneg fun _ h => (unit_pos (prime_info.mp (hP h)).1).le
  have hl := Real.log_natCast_nonneg Y
  have he : (base K * log Y) * (∏ p ∈ P, unitFactor p) ≤ 2 := by
    rw [ht] at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (∏ p ∈ P, unitFactor p) * base K * log Y by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) he s
  rw [mul_pow (base K * _)] at hh
  linarith only [mul_le_mul_of_nonneg_left hh h₀,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (base K * log Y)^s by positivity)]
end A239428.Translates
