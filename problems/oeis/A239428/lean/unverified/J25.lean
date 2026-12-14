import J24
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

def mu (A : Finset (ZMod P)) (z : ZMod P) : ℂ :=
  (∑ x ∈ A, stdAddChar (z*x))/(A.card:ℂ)

def lazyStep (A : Finset (ZMod P)) (z : ZMod P) := (mu A z+1)/2

def High (A : Finset (ZMod P)) (z : ZMod P) := 7/8 < (mu A z).re

theorem mu_zero (ha : A.Nonempty) : mu A 0 = 1 := by
  have := card_pos.mpr ha
  simp [mu,ne_of_gt this]

theorem zero_high (ha : A.Nonempty) : High A 0 := by
  rw [High,mu_zero ha]
  norm_num

theorem mu_bound (A : Finset (ZMod P)) (z : ZMod P) : ‖mu A z‖ ≤ 1 := by
  rcases A.eq_empty_or_nonempty with he|he
  · simp [mu,he]
  have hh := card_pos.mpr he
  rw [mu,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  apply (norm_sum_le ..).trans
  simp [AddChar.norm_apply]

theorem lazy_bound (A : Finset (ZMod P)) (z : ZMod P) : ‖lazyStep A z‖ ≤ 1 :=
  mean_bound (mu_bound ..) (norm_one.le)

theorem lazy_gap {z : ZMod P} (hz : ¬High A z) : ‖lazyStep A z‖ ≤ 31/32 := by
  have hh := mean_sq (mu A z) 1
  rw [norm_sub_sq,norm_one,map_one,mul_one] at hh
  have he := pow_le_pow_left₀ (norm_nonneg _) (mu_bound A z) 2
  unfold High at hz
  push Not at hz
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 31/32)
  unfold lazyStep
  linarith only [hz,he,hh]

theorem mu_real (ha : A.Nonempty) (z : ZMod P) :
    (mu A z).re*A.card = ∑ x ∈ A, (stdAddChar (z*x)).re := by
  have := card_pos.mpr ha
  have ht : mu A z*(A.card:ℂ) = ∑ x ∈ A, stdAddChar (z*x) :=
    by rw [mu,div_mul_cancel₀ _ (by exact_mod_cast this.ne' : (A.card:ℂ) ≠ 0)]
  simpa using congrArg Complex.re ht

end
end A239428.Cyclic
