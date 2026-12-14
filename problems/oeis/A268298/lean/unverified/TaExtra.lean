import TaSwap
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

noncomputable def taLeft (n : ℕ) : ℝ :=
  (if n.Prime then 0 else vonMangoldt.residueClass (1 : ZMod 1) n)/n

noncomputable def taRest (T X : ℝ) : ℝ :=
  ∑' n : ℕ, taLeft n * taK T (X-Real.log n)

lemma taLeft_sum : Summable taLeft :=
  vonMangoldt.summable_residueClass_non_primes_div (1:ZMod 1)

lemma taLeft_pos (n : ℕ) : 0 ≤ taLeft n := by
  unfold taLeft
  exact div_nonneg (by split;exact le_rfl;exact vonMangoldt.residueClass_nonneg _ _) (by positivity)

lemma taK_limit (T : ℝ) : Tendsto (taK T) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp (taWave_RL T (fun _ => 1))
  simpa only [Function.comp_def,mul_one,ta_wave_integral,Complex.zero_re] using h

lemma taRest_sum {T : ℝ} (ht : 0≤T) (X : ℝ) :
    HasSum (fun n : ℕ => taLeft n * taK T (X-Real.log n)) (taRest T X) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (taLeft_pos _) (taK_nonneg ht _))
    (fun n => mul_le_mul_of_nonneg_left (taK_le ht _) (taLeft_pos n)) (taLeft_sum.mul_right (T^2))

lemma taRest_limit {T : ℝ} (ht : 0≤T) : Tendsto (taRest T) atTop (𝓝 0) := by
  have h1 : ∀ n : ℕ, Tendsto (fun X : ℝ => taLeft n * taK T (X-Real.log n)) atTop (𝓝 0) := by
    intro n
    simpa only [mul_zero, Function.comp_def] using
      ((taK_limit T).comp (show Tendsto (fun X : ℝ => X-Real.log n) atTop atTop by
        refine tendsto_atTop.2 (fun b => ?_)
        filter_upwards [eventually_ge_atTop (b+Real.log n)] with x hx using by linarith)).const_mul (taLeft n)
  have h2 := tendsto_tsum_of_dominated_convergence (g:=fun _ : ℕ => (0:ℝ))
    (f:=fun X n => taLeft n * taK T (X-Real.log n)) (taLeft_sum.mul_right (T^2)) h1
    (by
      filter_upwards with X n
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (taLeft_pos _) (taK_nonneg ht _))]
      exact mul_le_mul_of_nonneg_left (taK_le ht _) (taLeft_pos n))
  rw [tsum_zero] at h2
  exact h2

lemma taCoef_le {σ : ℝ} (hs : 0<σ) {n : ℕ} (hn : n≠0) :
    taCoef σ n ≤ vonMangoldt.residueClass (1:ZMod 1) n/n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have h1 := Real.rpow_le_rpow_of_exponent_le h (show 1≤(1:ℝ)+σ by linarith)
  rw [Real.rpow_one] at h1
  rw [taCoef,if_neg hn]
  exact div_le_div_of_nonneg_left (vonMangoldt.residueClass_nonneg _ _) (by positivity) h1

lemma taCoef_nonprime {σ : ℝ} (hs : 0<σ) {n : ℕ} (hn : ¬n.Prime) :
    taCoef σ n ≤ taLeft n := by
  by_cases h : n=0
  · simp [taCoef,taLeft,h]
  rw [taLeft,if_neg hn];exact taCoef_le hs h

lemma taCoef_prime {σ Y : ℝ} (hs : 0<σ) {n : ℕ} (hn : n.Prime) (hy : 0<Y) (h : Y≤n) :
    taCoef σ n ≤ Real.log n/Y := by
  have he := vonMangoldt.residueClass_le (1:ZMod 1) n
  rw [vonMangoldt_apply_prime hn] at he
  exact (taCoef_le hs hn.ne_zero).trans (div_le_div₀ ((vonMangoldt.residueClass_nonneg _ _).trans he) he hy h)
