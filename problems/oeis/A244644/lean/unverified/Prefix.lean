import Core

namespace ArchimedesCount
open OMA.S_oeis_a244644

private def indexGuess (n : ℕ) : ℕ := (166096404744*n+9980044312) / 100000000000

private def smallTest (n : ℕ) : Bool :=
  let w := 4^(indexGuess n)
  let t := 10^n
  decide (1000000*w ≤ 4*287090*t ∧ 9*287100*t+1000000 ≤ 9000000*w)

theorem small_prefix (n : ℕ) (hn : n < 1001) : a n = K n := by
  have hc : ∀ i : Fin 1001, smallTest i = true := by decide +kernel
  have H := hc ⟨n,hn⟩
  change decide (_ ∧ _) = true at H
  obtain ⟨hl,hu⟩ := of_decide_eq_true H
  change 1000000*4^(indexGuess n) ≤ 4*287090*10^n at hl
  change 9*287100*10^n+1000000 ≤ 9000000*4^(indexGuess n) at hu
  have hL : (1000000:ℝ)*4^(indexGuess n) ≤ 4*287090*10^n := by exact_mod_cast hl
  have hU : (9:ℝ)*287100*10^n+1000000 ≤ 9000000*4^(indexGuess n) := by exact_mod_cast hu
  have h₁ : (287090:ℝ) / 1000000 ≤ A := by
    have h : (3.141592:ℝ)^3 < Real.pi^3 := by gcongr; exact Real.pi_gt_d6
    unfold A
    linarith
  have h₂ : A ≤ 287100 / 1000000 := by
    have h : Real.pi^3 < (3.141593:ℝ)^3 := by gcongr; exact Real.pi_lt_d6
    unfold A
    linarith
  have ht : 0 ≤ (10:ℝ)^n := by positivity
  have hlt : (4:ℝ)^(indexGuess n) ≤ 4*(A*10^n) := by
    linarith [mul_le_mul_of_nonneg_right h₁ ht]
  have hle : indexGuess n ≤ K n := by
    by_contra! h
    have hh := pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) (show K n+1 ≤ indexGuess n by omega)
    rw [pow_succ] at hh
    linarith [(bracket n).2]
  apply (count_eq_iff_good n).2
  apply good_of_margin
  linarith [mul_le_mul_of_nonneg_right h₂ ht, margin_lt (K n),
    pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) hle]

end ArchimedesCount
