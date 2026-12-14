import TaExtra
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

noncomputable def taPrime (A n : ℕ) : ℝ :=
  if n ∈ A.primeFactors then Real.log n else 0

lemma taPrime_pos (A n : ℕ) : 0 ≤ taPrime A n := by
  rw [taPrime];split
  next h =>
    have h1 := (Nat.mem_primeFactors.mp h).1.one_lt
    exact Real.log_nonneg (by exact_mod_cast h1.le)
  exact le_rfl

lemma taPrime_sum {A : ℕ} (ha : 0<A) :
    ∃ S ≤ Real.log A, HasSum (taPrime A) S := by
  refine ⟨∑ n ∈ A.primeFactors, taPrime A n,?_,hasSum_sum_of_ne_finset_zero (by
    intro n hn;rw [taPrime,if_neg hn])⟩
  have h0 : ∀ n ∈ A.primeFactors, 0<(n:ℝ) := fun n hn =>
    Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hn).1.pos
  calc
    _ = ∑ n ∈ A.primeFactors, Real.log n := sum_congr rfl (fun n hn => if_pos hn)
    _ = Real.log (∏ n ∈ A.primeFactors, (n:ℝ)) :=
      (Real.log_prod (f:=fun n : ℕ => (n:ℝ)) (fun n hn => (h0 n hn).ne')).symm
    _ ≤ Real.log A := Real.log_le_log (prod_pos h0) (by
      simpa only [Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd A)))

lemma ta_point {T X σ Y d : ℝ} {A : ℕ} (ht : 0<T) (hs : 0<σ) (hy : 0<Y)
    (hd : 0<d) (ha : 0<A)
    (h : ∀ n : ℕ, n.Prime → |X-Real.log n|<d → Y≤n ∧ n ∣ A) (n : ℕ) :
    taCoef σ n * taK T (X-Real.log n) ≤
      (1+Real.pi/d)^2 * (taCoef σ n * taK 1 (X-Real.log n) +
        taCoef σ n * taK 1 (X+Real.pi-Real.log n)) +
      taLeft n * taK T (X-Real.log n) + (T^2/Y)*taPrime A n := by
  have h0 := taCoef_nonneg σ n
  have h1 := taK_nonneg ht.le (X-Real.log n)
  have h2 := taK_nonneg (by norm_num : (0:ℝ)≤1) (X-Real.log n)
  have h3 := taK_nonneg (by norm_num : (0:ℝ)≤1) (X+Real.pi-Real.log n)
  have h4 := taLeft_pos n
  have h5 := taPrime_pos A n
  by_cases hh : |X-Real.log n|<d
  · by_cases hn : n.Prime
    · obtain ⟨h6,h7⟩ := h n hn hh
      apply le_add_of_nonneg_of_le (by positivity)
      rw [taPrime,if_pos (Nat.mem_primeFactors.mpr ⟨hn,h7,ha.ne'⟩)]
      calc
        _ ≤ Real.log n/Y * T^2 := mul_le_mul (taCoef_prime hs hn hy h6) (taK_le ht.le _)
          h1 (h0.trans (taCoef_prime hs hn hy h6))
        _ = _ := by ring
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (taCoef_nonprime hs hn) h1)) (by positivity)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    have hh' := mul_le_mul_of_nonneg_left (taK_tail ht.le hd (le_of_not_gt hh)) h0
    rw [show X-Real.log n+Real.pi=X+Real.pi-Real.log n by ring] at hh'
    linarith only [hh']
