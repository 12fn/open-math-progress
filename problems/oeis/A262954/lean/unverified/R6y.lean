import R6x
open OMA.S_oeis_a262954
namespace A262954
namespace Eight
open Finset SplitSieve ArithmeticFunction
noncomputable section
variable (c : Bool)
theorem reciprocal_variation {N M : ℕ} (h : N ≤ M) :
    |series c reciprocal M - series c reciprocal N| ≤ 2/((N:ℝ)+1) := by
  have ha (j : ℕ) (_ : N ≤ j) : reciprocal (j+2) ≤ reciprocal (j+1) := by
    unfold reciprocal
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hv := variation c h ha (by unfold reciprocal; positivity)
  have hp : 0 ≤ reciprocal (N+1) := by unfold reciprocal; positivity
  have hh := mul_le_mul_of_nonneg_right (bound c N).2 hp
  have hs := mul_le_mul_of_nonneg_right (sub_le_self 2 (bound c N).1) hp
  rw [abs_le,show (2:ℝ)/((N:ℝ)+1) = 2*reciprocal (N+1) by simp [reciprocal,div_eq_mul_inv]]
  constructor <;> linarith only [hv.1,hv.2,hh,hs]

theorem reciprocal_pos {N : ℕ} (hn : 1 ≤ N) : 1/6 ≤ series c reciprocal N := by
  by_cases hh : 3 ≤ N
  · have h := (abs_le.mp (reciprocal_variation c hh)).1
    have he : 2/3 ≤ series c reciprocal 3 := by
      rw [series,show Icc 1 3 = ({1,2,3}:Finset ℕ) by decide]
      cases c <;> norm_num [symb,reciprocal]
    norm_num at h
    linarith
  interval_cases N <;> cases c <;> norm_num [series,symb,reciprocal,show Icc 1 2 = ({1,2}:Finset ℕ) by decide]
theorem twisted_abs (N : ℕ) : |series c logRec N| ≤ 4 := by
  have h (j : ℕ) : |series c logRec j| ≤ (j:ℝ) := by
    unfold series
    apply le_trans (abs_sum_le_sum_abs ..)
    apply le_trans (b:=∑ _i ∈ Icc 1 j, (1:ℝ))
    · apply sum_le_sum
      intro i hi
      obtain ⟨hp,hl⟩ := logRec_bound i (mem_Icc.mp hi).1
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_one₀ (symb_abs c _) hp hl
    · simp
  by_cases hn : N ≤ 2
  · exact (h N).trans (by exact_mod_cast (show N ≤ 4 by omega))
  have hv := variation c (show 2 ≤ N by omega) logRec_anti (logRec_bound _ (Nat.succ_pos N)).1
  have he := abs_le.mp (h 2)
  have hh := bound c 2
  rw [abs_le]
  norm_num at he hv
  have ha := logRec_bound 3 (by decide)
  have hb := mul_le_mul hh.2 ha.2 ha.1 (by norm_num)
  have hc := mul_le_mul (sub_le_self 2 hh.1) ha.2 ha.1 (by norm_num)
  constructor <;> linarith only [hb,hc,hv,he]


theorem twisted_eq (N : ℕ) :
    series c logRec N = ∑ q ∈ Icc 1 N, symb c q * Λ q / q * series c reciprocal (N/q) := by
  let f (q j : ℕ) := symb c q * Λ q / q * (symb c j * reciprocal j)
  have hh (d q : ℕ) (hq : q ∈ d.divisors) :
      f q (d/q) = symb c d * Λ q / d := by
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1
    have hi : symb c d = symb c q * symb c (d/q) := by rw [← symb_mul c,he]
    have hj : (q:ℝ)*↑(d/q:ℕ) = d := by exact_mod_cast he
    unfold f reciprocal
    rw [hi,← hj]
    ring
  have h₁ : series c logRec N = ∑ d ∈ Icc 1 N, ∑ q ∈ d.divisors, f q (d/q) := by
    apply sum_congr rfl
    intro d _
    rw [sum_congr rfl (hh d),← sum_div,← mul_sum,vonMangoldt_sum,logRec,mul_div_assoc]
  rw [h₁,Arc.hyp_sum]
  simp only [series,mul_sum,f]

def twisted (N : ℕ) := ∑ q ∈ Icc 1 N, symb c q * Λ q / q

theorem twisted_error {N : ℕ} (hn : 0 < N) :
    |twisted c N * series c reciprocal N - series c logRec N| ≤ 14 := by
  rw [twisted,twisted_eq,sum_mul,← sum_sub_distrib]
  have h₀ : (0:ℝ) < N := by positivity
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (b:=∑ q ∈ Icc 1 N, 2*(Λ q / N))
  · apply sum_le_sum
    intro q hq
    have hp : 0 < q := (mem_Icc.mp hq).1
    rw [← mul_sub,abs_mul]
    have h₁ := show |series c reciprocal N - series c reciprocal (N/q)| ≤ 2*((q:ℝ)/N) from
      (reciprocal_variation c (Nat.div_le_self N q)).trans ((by ring : (2:ℝ)/((↑(N/q:ℕ):ℝ)+1) =
        2*(1/((↑(N/q:ℕ):ℝ)+1))).le.trans (mul_le_mul_of_nonneg_left (floor_recip hn hp) (by norm_num)))
    have h₂ : |symb c q * Λ q / q| ≤ Λ q / q := by
      rw [abs_div,abs_mul,abs_of_nonneg vonMangoldt_nonneg,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left vonMangoldt_nonneg (symb_abs c q)) (by positivity)
    apply le_trans (mul_le_mul h₂ h₁ (abs_nonneg _)
      (div_nonneg vonMangoldt_nonneg (by positivity)))
    exact le_of_eq (by field_simp)
  rw [← mul_sum,← sum_div,← mul_div_assoc,div_le_iff₀ h₀]
  linarith only [psi_bound N]

theorem twisted_le {N : ℕ} (hn : 0 < N) : |twisted c N| ≤ 108 := by
  have hv := abs_le.mp (twisted_error c hn)
  have he := abs_le.mp (twisted_abs c N)
  have h : |twisted c N * series c reciprocal N| ≤ 18 :=
    abs_le.mpr (by constructor <;> linarith)
  rw [abs_mul] at h
  have hs := (reciprocal_pos c hn).trans (le_abs_self _)
  linarith only [h,mul_le_mul_of_nonneg_left hs (abs_nonneg (twisted c N))]



end
end Eight

end A262954
