import Mathlib

/-!
# Coefficients of quasi-subordinate functions: the conjecture of Ren, Owa and Fukui (1991)

F. Ren, S. Owa, S. Fukui, Some inequalities on quasi-subordinate functions,
Bull. Austral. Math. Soc. 43 (1991), 317-324, doi 10.1017/S0004972700029117, Section 3.

If `g` is quasi-subordinate to `f`, with coefficients `b_k` and `a_k`, how large can `|b_n|` be, compared
with `max (|a_0|, ..., |a_n|)`? The conjecture says: at most `c n = max (1 + 2t - t^n - t^(n+1))` times as
large. The theorem `main` says that this is false for every `n ≥ 3`, and that the best constant lies
between `√(n+1) / 2` and `√(n+1)`.
-/

open Complex Metric Finset

namespace QuasiSub

/-- The open unit disc. -/
abbrev D : Set ℂ := ball (0 : ℂ) 1

/-- `g` is quasi-subordinate to `f`: `g z = φ z * f (w z)` in the unit disc, where `φ` and `w` are
analytic and bounded by one there, and `w 0 = 0`. -/
def QuasiSubordinate (g f : ℂ → ℂ) : Prop :=
  ∃ φ w : ℂ → ℂ, DifferentiableOn ℂ φ D ∧ DifferentiableOn ℂ w D ∧
    (∀ z ∈ D, ‖φ z‖ ≤ 1) ∧ (∀ z ∈ D, ‖w z‖ ≤ 1) ∧ w 0 = 0 ∧ ∀ z ∈ D, g z = φ z * f (w z)

/-- The `n`-th Taylor coefficient at 0. -/
noncomputable def coeff (h : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n h 0 / (n.factorial : ℂ)

/-- The constant of the conjecture: the maximum of `1 + 2t - t^n - t^(n+1)` over `0 ≤ t ≤ 1`. -/
noncomputable def c (n : ℕ) : ℝ :=
  sSup ((fun t : ℝ => 1 + 2 * t - t ^ n - t ^ (n + 1)) '' Set.Icc 0 1)

/-- The inequality (3.1) with the constant `C`, for all pairs of functions. -/
def Bound (n : ℕ) (C : ℝ) : Prop :=
  ∀ f g : ℂ → ℂ, DifferentiableOn ℂ f D → DifferentiableOn ℂ g D → QuasiSubordinate g f →
    ∀ M : ℝ, (∀ k ≤ n, ‖coeff f k‖ ≤ M) → ‖coeff g n‖ ≤ C * M

/-! ### Taylor coefficients -/

lemma zero_mem_D : (0 : ℂ) ∈ D := by simp

lemma analyticAt_of_D {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h D) : AnalyticAt ℂ h 0 :=
  hh.analyticAt (isOpen_ball.mem_nhds zero_mem_D)

lemma coeff_congr {h k : ℂ → ℂ} (e : ∀ z ∈ D, h z = k z) (n : ℕ) : coeff h n = coeff k n := by
  unfold coeff
  rw [Filter.EventuallyEq.iteratedDeriv_eq n
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds zero_mem_D) e)]

lemma coeff_mul {h k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0) (n : ℕ) :
    coeff (fun z => h z * k z) n = ∑ i ∈ range (n + 1), coeff h i * coeff k (n - i) := by
  unfold coeff
  have := iteratedDeriv_mul (n := n) (hh.contDiffAt) (hk.contDiffAt)
  rw [show (fun z => h z * k z) = h * k from rfl, this, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h3 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h4 : (n.choose i : ℂ) * i.factorial * (n - i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  field_simp
  rw [← h4]; ring

lemma analytic_poly (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => ∑ k ∈ range N, a k * z ^ k) z := by
  apply Differentiable.analyticAt; fun_prop

lemma coeff_poly (a : ℕ → ℂ) (N n : ℕ) :
    coeff (fun z => ∑ k ∈ range N, a k * z ^ k) n = if n < N then a n else 0 := by
  unfold coeff
  rw [iteratedDeriv_fun_sum (fun i _ => by
    apply AnalyticAt.contDiffAt; apply Differentiable.analyticAt; fun_prop)]
  have : ∀ k ∈ range N, iteratedDeriv n (fun z : ℂ => a k * z ^ k) 0
      = if k = n then a n * n.factorial else 0 := by
    intro k _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  by_cases h : n < N <;> simp [h, h1]

/-! ### The reduction: sums of absolute values of the coefficients of `φ` -/

/-- For every `φ` bounded by one there are `f` and `g` such that all coefficients of `f` have absolute
value one up to `n` and the coefficient of `g` is the sum of the absolute values of the first `n + 1`
coefficients of `φ`. -/
lemma reduction {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ D) (h1 : ∀ z ∈ D, ‖φ z‖ ≤ 1) (n : ℕ) :
    ∃ f g : ℂ → ℂ, DifferentiableOn ℂ f D ∧ DifferentiableOn ℂ g D ∧ QuasiSubordinate g f ∧
      (∀ k ≤ n, ‖coeff f k‖ = 1) ∧ ‖coeff g n‖ = ∑ i ∈ range (n + 1), ‖coeff φ i‖ := by
  let s : ℕ → ℂ := fun i => if coeff φ i = 0 then 1 else (starRingEnd ℂ) (coeff φ i) / ‖coeff φ i‖
  have hs : ∀ i, ‖s i‖ = 1 := by
    intro i
    by_cases h : coeff φ i = 0
    · simp [s, h]
    · simp [s, h]
  have hs2 : ∀ i, coeff φ i * s i = (‖coeff φ i‖ : ℂ) := by
    intro i
    by_cases h : coeff φ i = 0
    · simp [s, h]
    · have h' : (‖coeff φ i‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
      simp only [s, h, if_false]
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; field_simp
  let f : ℂ → ℂ := fun z => ∑ k ∈ range (n + 1), s (n - k) * z ^ k
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have cf : ∀ k ≤ n, coeff f k = s (n - k) := by
    intro k hk
    have := coeff_poly (fun k => s (n - k)) (n + 1) k
    simpa [f, Nat.lt_succ_iff, hk] using this
  refine ⟨f, fun z => φ z * f z, hf.differentiableOn, hφ.mul hf.differentiableOn,
    ⟨φ, fun z => z, hφ, differentiableOn_id, h1, fun z hz => (show ‖z‖ < 1 by simpa using hz).le, rfl, fun _ _ => rfl⟩,
    fun k hk => by rw [cf k hk, hs], ?_⟩
  rw [coeff_mul (analyticAt_of_D hφ) (hf.analyticAt 0)]
  have : ∑ i ∈ range (n + 1), coeff φ i * coeff f (n - i)
      = ((∑ i ∈ range (n + 1), ‖coeff φ i‖ : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    rw [cf (n - i) (Nat.sub_le _ _), Nat.sub_sub_self hi, hs2]
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]

/-- The sum of the first `n + 1` absolute values is a lower bound for every admissible constant. -/
lemma le_of_bound {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ D) (h1 : ∀ z ∈ D, ‖φ z‖ ≤ 1) {n : ℕ} {C : ℝ}
    (hC : Bound n C) : ∑ i ∈ range (n + 1), ‖coeff φ i‖ ≤ C := by
  obtain ⟨f, g, hf, hg, hq, h2, h3⟩ := reduction hφ h1 n
  have := hC f g hf hg hq 1 (fun k hk => (h2 k hk).le)
  rwa [h3, mul_one] at this

/-! ### The first function -/

noncomputable def φ₁ (z : ℂ) : ℂ := (2 - 3 * z + 4 * z ^ 2) / (4 - 3 * z + 2 * z ^ 2)

lemma key₁ (z : ℂ) : ‖4 - 3 * z + 2 * z ^ 2‖ ^ 2 - ‖2 - 3 * z + 4 * z ^ 2‖ ^ 2
    = 12 * (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 - z.re) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pow_two]
  ring

lemma lt₁ {z : ℂ} (hz : z ∈ D) : ‖2 - 3 * z + 4 * z ^ 2‖ < ‖4 - 3 * z + 2 * z ^ 2‖ := by
  have h : ‖z‖ < 1 := by simpa using hz
  have h2 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h0 := norm_nonneg z
  have h3 : 0 < 12 * (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 - z.re) := by
    apply mul_pos <;> nlinarith
  rw [← key₁] at h3
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

lemma den₁ {z : ℂ} (hz : z ∈ D) : 4 - 3 * z + 2 * z ^ 2 ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (lt₁ hz))

lemma diff₁ : DifferentiableOn ℂ φ₁ D := by
  unfold φ₁
  exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => den₁ hz

lemma bd₁ : ∀ z ∈ D, ‖φ₁ z‖ ≤ 1 := by
  intro z hz
  unfold φ₁
  rw [norm_div]
  exact div_le_one_of_le₀ (lt₁ hz).le (norm_nonneg _)

lemma rec₁ (n : ℕ) : ∑ i ∈ range (n + 1), coeff φ₁ i *
      (if n - i < 3 then ![4, -3, 2] (Fin.ofNat 3 (n - i)) else 0)
    = if n < 3 then ![2, -3, 4] (Fin.ofNat 3 n) else 0 := by
  have e : ∀ z ∈ D, φ₁ z * (∑ k ∈ range 3, ![4, -3, 2] (Fin.ofNat 3 k) * z ^ k)
      = ∑ k ∈ range 3, (![2, -3, 4] (Fin.ofNat 3 k) : ℂ) * z ^ k := by
    intro z hz
    have := den₁ hz
    have h2 : φ₁ z * (4 - 3 * z + 2 * z ^ 2) = 2 - 3 * z + 4 * z ^ 2 := by
      unfold φ₁; field_simp
    simp [Finset.sum_range_succ, Fin.ofNat] at *
    linear_combination h2
  have h := coeff_congr e n
  rw [coeff_mul (analyticAt_of_D diff₁) (analytic_poly _ 3 0), coeff_poly] at h
  simpa only [coeff_poly] using h

lemma coeffs₁ : coeff φ₁ 0 = 1 / 2 ∧ coeff φ₁ 1 = -3 / 8 ∧ coeff φ₁ 2 = 15 / 32 ∧
    coeff φ₁ 3 = 69 / 128 ∧ coeff φ₁ 4 = 87 / 512 ∧ coeff φ₁ 5 = -291 / 2048 ∧
    coeff φ₁ 6 = -1569 / 8192 ∧ coeff φ₁ 7 = -2379 / 32768 ∧ coeff φ₁ 8 = 5415 / 131072 ∧
    coeff φ₁ 9 = 35277 / 524288 ∧ coeff φ₁ 10 = 62511 / 2097152 ∧
    coeff φ₁ 11 = -94683 / 8388608 ∧ coeff φ₁ 12 = -784137 / 33554432 := by
  have r0 := rec₁ 0
  have r1 := rec₁ 1
  have r2 := rec₁ 2
  have r3 := rec₁ 3
  have r4 := rec₁ 4
  have r5 := rec₁ 5
  have r6 := rec₁ 6
  have r7 := rec₁ 7
  have r8 := rec₁ 8
  have r9 := rec₁ 9
  have r10 := rec₁ 10
  have r11 := rec₁ 11
  have r12 := rec₁ 12
  simp [Finset.sum_range_succ, Fin.ofNat] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  have a0 : coeff φ₁ 0 = 1 / 2 := by linear_combination r0 / 4
  have a1 : coeff φ₁ 1 = -3 / 8 := by linear_combination r1 / 4 + 3 / 4 * a0
  have a2 : coeff φ₁ 2 = 15 / 32 := by linear_combination r2 / 4 + 3 / 4 * a1 - a0 / 2
  have a3 : coeff φ₁ 3 = 69 / 128 := by linear_combination r3 / 4 + 3 / 4 * a2 - a1 / 2
  have a4 : coeff φ₁ 4 = 87 / 512 := by linear_combination r4 / 4 + 3 / 4 * a3 - a2 / 2
  have a5 : coeff φ₁ 5 = -291 / 2048 := by linear_combination r5 / 4 + 3 / 4 * a4 - a3 / 2
  have a6 : coeff φ₁ 6 = -1569 / 8192 := by linear_combination r6 / 4 + 3 / 4 * a5 - a4 / 2
  have a7 : coeff φ₁ 7 = -2379 / 32768 := by linear_combination r7 / 4 + 3 / 4 * a6 - a5 / 2
  have a8 : coeff φ₁ 8 = 5415 / 131072 := by linear_combination r8 / 4 + 3 / 4 * a7 - a6 / 2
  have a9 : coeff φ₁ 9 = 35277 / 524288 := by linear_combination r9 / 4 + 3 / 4 * a8 - a7 / 2
  have a10 : coeff φ₁ 10 = 62511 / 2097152 := by linear_combination r10 / 4 + 3 / 4 * a9 - a8 / 2
  have a11 : coeff φ₁ 11 = -94683 / 8388608 := by
    linear_combination r11 / 4 + 3 / 4 * a10 - a9 / 2
  have a12 : coeff φ₁ 12 = -784137 / 33554432 := by
    linear_combination r12 / 4 + 3 / 4 * a11 - a10 / 2
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

/-! ### Golay pairs -/

/-- Two finite sequences of length `L` with entries of absolute value one such that
`|A(z)|^2 + |B(z)|^2 = 2L` for the two polynomials on the unit circle. -/
def Golay (L : ℕ) (a b : ℕ → ℂ) : Prop :=
  (∀ k < L, ‖a k‖ = 1) ∧ (∀ k < L, ‖b k‖ = 1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖∑ k ∈ range L, a k * z ^ k‖ ^ 2 + ‖∑ k ∈ range L, b k * z ^ k‖ ^ 2 = 2 * L

lemma parallelogram (x y : ℂ) : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp; ring

/-- The doubling step of Golay, Shapiro and Rudin. -/
lemma Golay.double {L : ℕ} {a b : ℕ → ℂ} (h : Golay L a b) :
    Golay (L + L) (fun k => if k < L then a k else b (k - L))
      (fun k => if k < L then a k else -b (k - L)) := by
  obtain ⟨ha, hb, hs⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    by_cases h : k < L
    · simp [h, ha k h]
    · simp only [h, if_false]; exact hb _ (by omega)
  · intro k hk
    by_cases h : k < L
    · simp [h, ha k h]
    · simp only [h, if_false, norm_neg]; exact hb _ (by omega)
  · intro z hz
    have e1 : ∑ k ∈ range (L + L), (if k < L then a k else b (k - L)) * z ^ k
        = ∑ k ∈ range L, a k * z ^ k + z ^ L * ∑ k ∈ range L, b k * z ^ k := by
      rw [Finset.sum_range_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
      · exact Finset.sum_congr rfl fun k hk => by simp [pow_add]; ring
    have e2 : ∑ k ∈ range (L + L), (if k < L then a k else -b (k - L)) * z ^ k
        = ∑ k ∈ range L, a k * z ^ k - z ^ L * ∑ k ∈ range L, b k * z ^ k := by
      rw [Finset.sum_range_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
      · exact Finset.sum_congr rfl fun k hk => by simp [pow_add]; ring
    rw [e1, e2, parallelogram, norm_mul, norm_pow, hz, one_pow, one_mul, hs z hz]
    push_cast; ring

lemma golay_one : Golay 1 (fun _ => 1) (fun _ => 1) := by
  refine ⟨by simp, by simp, fun z _ => ?_⟩
  simp; norm_num

lemma golay_pow (m : ℕ) : ∃ a b, Golay (2 ^ m) a b := by
  induction m with
  | zero => exact ⟨_, _, golay_one⟩
  | succ m ih =>
    obtain ⟨a, b, h⟩ := ih
    have h := h.double
    rw [← mul_two, ← pow_succ] at h
    exact ⟨_, _, h⟩

/-- Golay's pair of length 10. -/
def a₁₀ : ℕ → ℂ := fun k => ![1, 1, -1, 1, -1, 1, -1, -1, 1, 1] (Fin.ofNat 10 k)
def b₁₀ : ℕ → ℂ := fun k => ![1, 1, -1, 1, 1, 1, 1, 1, -1, -1] (Fin.ofNat 10 k)

lemma golay_ten : Golay 10 a₁₀ b₁₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; interval_cases k <;> simp [a₁₀, Fin.ofNat]
  · intro k hk; interval_cases k <;> simp [b₁₀, Fin.ofNat]
  · intro z hz
    have h0 : z ≠ 0 := by rintro rfl; simp at hz
    have hc : (starRingEnd ℂ) z = z⁻¹ := (Complex.inv_eq_conj hz).symm
    have : ((‖∑ k ∈ range 10, a₁₀ k * z ^ k‖ ^ 2 + ‖∑ k ∈ range 10, b₁₀ k * z ^ k‖ ^ 2 : ℝ) : ℂ)
        = ((2 * (10 : ℕ) : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, a₁₀, b₁₀, Fin.ofNat]
      simp [hc]
      field_simp
      ring
    exact_mod_cast this

/-- A Golay pair of length `L` gives a function bounded by one whose first `L` coefficients all have
absolute value `1 / √(2L)`. -/
lemma Golay.function {L : ℕ} (hL : 0 < L) {a b : ℕ → ℂ} (h : Golay L a b) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ D ∧ (∀ z ∈ D, ‖φ z‖ ≤ 1) ∧
      ∑ i ∈ range L, ‖coeff φ i‖ = √(L / 2) := by
  obtain ⟨ha, -, hs⟩ := h
  set r : ℝ := √(2 * L) with hr
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have r0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have r2 : r ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
  let φ : ℂ → ℂ := fun z => ∑ k ∈ range L, (a k / r) * z ^ k
  have hd : Differentiable ℂ φ := by unfold φ; fun_prop
  have e : ∀ z, φ z = (∑ k ∈ range L, a k * z ^ k) / r := by
    intro z; simp only [φ, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨φ, hd.differentiableOn, ?_, ?_⟩
  · intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := D) isBounded_ball
      hd.diffContOnCl ?_ (subset_closure hz)
    intro z hz
    have hz : ‖z‖ = 1 := by
      rw [frontier_ball (0 : ℂ) one_ne_zero] at hz; simpa using hz
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0]
    apply div_le_one_of_le₀ _ r0.le
    apply le_of_sq_le_sq _ r0.le
    rw [r2, ← hs z hz]
    linarith [sq_nonneg ‖∑ k ∈ range L, b k * z ^ k‖]
  · have : ∀ i ∈ range L, ‖coeff φ i‖ = 1 / r := by
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [show coeff φ i = a i / r by simp only [φ]; rw [coeff_poly]; simp [hi]]
      rw [norm_div, ha i hi, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    rw [r2]; ring

/-! ### Upper bounds for the constant of the conjecture -/

/-- Bernoulli's inequality as a tangent line. -/
lemma tangent {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (n : ℕ) :
    s ^ n + n * s ^ n / s * (t - s) ≤ t ^ n := by
  have h : -2 ≤ t / s - 1 := by have := div_nonneg ht hs.le; linarith
  have := one_add_mul_le_pow h n
  have h2 := mul_le_mul_of_nonneg_left this (pow_nonneg hs.le n)
  rw [show 1 + (t / s - 1) = t / s by ring, ← mul_pow, mul_div_cancel₀ _ hs.ne'] at h2
  refine le_trans (le_of_eq ?_) h2
  field_simp

lemma mono_U {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {m n : ℕ} (h : m ≤ n) :
    1 + 2 * t - t ^ m - t ^ (m + 1) ≤ 1 + 2 * t - t ^ n - t ^ (n + 1) := by
  have a := pow_le_pow_of_le_one h0 h1 h
  have b := pow_le_pow_of_le_one h0 h1 (Nat.succ_le_succ h)
  simp only [Nat.succ_eq_add_one] at b
  linarith

lemma U_lt_three {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {n : ℕ} : 1 + 2 * t - t ^ n - t ^ (n + 1) < 3 := by
  have := pow_nonneg h0 n
  have := pow_nonneg h0 (n + 1)
  rcases h1.lt_or_eq with h | rfl
  · linarith
  · norm_num

lemma U3 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 + 2 * t - t ^ 3 - t ^ (3 + 1) < 241 / 128 := by
  have a := tangent (s := 3 / 5) (by norm_num) h0 3
  have b := tangent (s := 3 / 5) (by norm_num) h0 (3 + 1)
  norm_num at a b ⊢; linarith

lemma U4 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 + 2 * t - t ^ 4 - t ^ (4 + 1) < 1051 / 512 := by
  have a := tangent (s := 9 / 14) (by norm_num) h0 4
  have b := tangent (s := 9 / 14) (by norm_num) h0 (4 + 1)
  norm_num at a b ⊢; linarith

lemma U5 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 + 2 * t - t ^ 5 - t ^ (5 + 1) < 4495 / 2048 := by
  have a := tangent (s := 2 / 3) (by norm_num) h0 5
  have b := tangent (s := 2 / 3) (by norm_num) h0 (5 + 1)
  norm_num at a b ⊢; linarith

lemma U9 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 + 2 * t - t ^ 9 - t ^ (9 + 1) < 19549 / 8192 := by
  have a := tangent (s := 13 / 17) (by norm_num) h0 9
  have b := tangent (s := 13 / 17) (by norm_num) h0 (9 + 1)
  norm_num at a b ⊢; linarith

lemma U17 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 + 2 * t - t ^ 17 - t ^ (17 + 1) < 5447059 / 2097152 := by
  have a := tangent (s := 21 / 25) (by norm_num) h0 17
  have b := tangent (s := 21 / 25) (by norm_num) h0 (17 + 1)
  norm_num at a b ⊢; linarith

lemma U18 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 + 2 * t - t ^ 18 - t ^ (18 + 1) < 88315813 / 33554432 := by
  have a := tangent (s := 11 / 13) (by norm_num) h0 18
  have b := tangent (s := 11 / 13) (by norm_num) h0 (18 + 1)
  norm_num at a b ⊢; linarith

lemma sum_mono (φ : ℂ → ℂ) {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ range m, ‖coeff φ i‖ ≤ ∑ i ∈ range n, ‖coeff φ i‖ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => norm_nonneg _

lemma sums₁ : ∑ i ∈ range 4, ‖coeff φ₁ i‖ = 241 / 128 ∧ ∑ i ∈ range 5, ‖coeff φ₁ i‖ = 1051 / 512 ∧
    ∑ i ∈ range 6, ‖coeff φ₁ i‖ = 4495 / 2048 ∧ ∑ i ∈ range 7, ‖coeff φ₁ i‖ = 19549 / 8192 ∧
    ∑ i ∈ range 11, ‖coeff φ₁ i‖ = 5447059 / 2097152 ∧
    ∑ i ∈ range 13, ‖coeff φ₁ i‖ = 88315813 / 33554432 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := coeffs₁
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    a11, a12, norm_div, norm_neg, norm_one, Complex.norm_ofNat]
  norm_num

/-- For every `n ≥ 3` some `φ` beats every value `1 + 2t - t^n - t^(n+1)`. -/
lemma exists_phi {n : ℕ} (hn : 3 ≤ n) : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ D ∧ (∀ z ∈ D, ‖φ z‖ ≤ 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + 2 * t - t ^ n - t ^ (n + 1) < ∑ i ∈ range (n + 1), ‖coeff φ i‖ := by
  obtain ⟨s3, s4, s5, s6, s10, s12⟩ := sums₁
  by_cases h : n ≤ 18
  · refine ⟨φ₁, diff₁, bd₁, fun t ht => ?_⟩
    obtain ⟨h0, h1⟩ := ht
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ (6 ≤ n ∧ n ≤ 9) ∨ (10 ≤ n ∧ n ≤ 17) ∨ n = 18) with
      rfl | rfl | rfl | ⟨a, b⟩ | ⟨a, b⟩ | rfl
    · rw [s3]; exact U3 h0 h1
    · rw [s4]; exact U4 h0 h1
    · rw [s5]; exact U5 h0 h1
    · exact ((mono_U h0 h1 b).trans_lt (U9 h0 h1)).trans_le (s6 ▸ sum_mono φ₁ (by omega))
    · exact ((mono_U h0 h1 b).trans_lt (U17 h0 h1)).trans_le (s10 ▸ sum_mono φ₁ (by omega))
    · exact (U18 h0 h1).trans_le (s12 ▸ sum_mono φ₁ (by omega))
  · obtain ⟨φ, h1, h2, h3⟩ := golay_ten.double.function (by norm_num)
    refine ⟨φ, h1, h2, fun t ht => ?_⟩
    have : (3 : ℝ) ≤ √(((10 + 10 : ℕ) : ℝ) / 2) := by
      apply Real.le_sqrt_of_sq_le; norm_num
    exact (U_lt_three ht.1 ht.2).trans_le (this.trans (h3 ▸ sum_mono φ (by omega)))

/-! ### The main statements -/

lemma c_lt {n : ℕ} {x : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + 2 * t - t ^ n - t ^ (n + 1) < x) :
    c n < x := by
  have hc : IsCompact ((fun t : ℝ => 1 + 2 * t - t ^ n - t ^ (n + 1)) '' Set.Icc 0 1) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨t, ht, e⟩ := hc.sSup_mem ((Set.nonempty_Icc.mpr zero_le_one).image _)
  unfold c
  rw [← e]
  exact h t ht

/-- **The conjecture is false for every `n ≥ 3`.** There are `f` and `g`, analytic in the unit disc, with
`g` quasi-subordinate to `f`, such that the coefficients of `f` up to `n` have absolute value one and the
`n`-th coefficient of `g` is larger than the conjectured constant. -/
theorem counterexample {n : ℕ} (hn : 3 ≤ n) :
    ∃ f g : ℂ → ℂ, DifferentiableOn ℂ f D ∧ DifferentiableOn ℂ g D ∧ QuasiSubordinate g f ∧
      (∀ k ≤ n, ‖coeff f k‖ = 1) ∧ c n < ‖coeff g n‖ := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_phi hn
  obtain ⟨f, g, hf, hg, hq, h4, h5⟩ := reduction h1 h2 n
  exact ⟨f, g, hf, hg, hq, h4, h5 ▸ c_lt h3⟩

theorem conjecture_false {n : ℕ} (hn : 3 ≤ n) : ¬ Bound n (c n) := by
  intro h
  obtain ⟨φ, h1, h2, h3⟩ := exists_phi hn
  exact (c_lt h3).not_ge (le_of_bound h1 h2 h)

/-- The first case, with numbers. -/
theorem case_three : c 3 < 241 / 128 ∧ ∀ C, Bound 3 C → 241 / 128 ≤ C :=
  ⟨c_lt fun _ ht => U3 ht.1 ht.2, fun _ h => sums₁.1 ▸ le_of_bound diff₁ bd₁ h⟩

/-- **The best constant is not bounded:** some number larger than `√(n+1) / 2` is below every constant `C`
with `Bound n C`. -/
theorem lower_bound (n : ℕ) : ∃ x : ℝ, √(n + 1) / 2 < x ∧ ∀ C, Bound n C → x ≤ C := by
  obtain ⟨m, h1, h2⟩ : ∃ m, 2 ^ m ≤ n + 1 ∧ n + 1 < 2 ^ (m + 1) :=
    ⟨Nat.log 2 (n + 1), Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
  obtain ⟨a, b, hg⟩ := golay_pow m
  obtain ⟨φ, d1, d2, d3⟩ := hg.function (by positivity)
  refine ⟨√(((2 ^ m : ℕ) : ℝ) / 2), ?_, fun C h => d3 ▸ (sum_mono φ h1).trans (le_of_bound d1 d2 h)⟩
  rw [show √((n : ℝ) + 1) / 2 = √(((n : ℝ) + 1) / 4) by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_lt_sqrt (by positivity)
  have : ((n : ℝ) + 1) < 2 ^ (m + 1) := by exact_mod_cast h2
  push_cast
  rw [pow_succ] at this
  linarith

/-! ### The upper bound -/

lemma split_first {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) :
    DifferentiableOn ℂ (dslope f 0) D ∧ ∀ z, f z = f 0 + z * dslope f 0 z := by
  refine ⟨(differentiableOn_dslope (isOpen_ball.mem_nhds zero_mem_D)).mpr hf, fun z => ?_⟩
  have := sub_smul_dslope f 0 z
  simp only [sub_zero, smul_eq_mul] at this
  rw [this]; ring

lemma coeff_zero (h : ℂ → ℂ) : coeff h 0 = h 0 := by simp [coeff]

lemma coeff_add {h k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0) (n : ℕ) :
    coeff (fun z => h z + k z) n = coeff h n + coeff k n := by
  unfold coeff
  rw [show (fun z => h z + k z) = h + k from rfl, iteratedDeriv_add hh.contDiffAt hk.contDiffAt,
    add_div]

lemma coeff_pow (m n : ℕ) : coeff (fun z : ℂ => z ^ m) n = if n = m then 1 else 0 := by
  unfold coeff
  rw [iteratedDeriv_fun_pow_zero]
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  by_cases h : n = m
  · subst h; simp [h1]
  · simp [h]

lemma coeff_pow_mul {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (m n : ℕ) :
    coeff (fun z => z ^ m * h z) n = if m ≤ n then coeff h (n - m) else 0 := by
  rw [coeff_mul (by fun_prop) hh]
  simp only [coeff_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
    Nat.lt_succ_iff]

lemma coeff_const_succ (a : ℂ) (n : ℕ) : coeff (fun _ => a) (n + 1) = 0 := by
  simp [coeff, iteratedDeriv_const]

lemma coeff_succ {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (n : ℕ) :
    coeff f (n + 1) = coeff (dslope f 0) n := by
  obtain ⟨h1, h2⟩ := split_first hf
  have h3 := analyticAt_of_D h1
  have h4 : AnalyticAt ℂ (fun z => z ^ 1 * dslope f 0 z) 0 := by fun_prop
  have e : coeff f (n + 1) = coeff (fun z => f 0 + z ^ 1 * dslope f 0 z) (n + 1) :=
    coeff_congr (fun z _ => by rw [pow_one]; exact h2 z) _
  rw [e, coeff_add analyticAt_const h4, coeff_const_succ, coeff_pow_mul h3]
  simp

/-- Taylor's formula with an analytic remainder. -/
lemma taylor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (N : ℕ) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k D ∧
      ∀ z, f z = ∑ i ∈ range N, coeff f i * z ^ i + z ^ N * k z := by
  induction N generalizing f with
  | zero => exact ⟨f, hf, by simp⟩
  | succ N ih =>
    obtain ⟨h1, h2⟩ := split_first hf
    obtain ⟨k, hk, e⟩ := ih h1
    refine ⟨k, hk, fun z => ?_⟩
    rw [h2 z, e z, Finset.sum_range_succ', coeff_zero, mul_add, Finset.mul_sum]
    have : ∀ i ∈ range N, z * (coeff (dslope f 0) i * z ^ i) = coeff f (i + 1) * z ^ (i + 1) := by
      intro i _; rw [coeff_succ hf]; ring
    rw [Finset.sum_congr rfl this]; ring

open Real in
/-- The mean of `|h|^2` on the circle with radius `r`. -/
noncomputable def mean (r : ℝ) (h : ℂ → ℂ) : ℝ := circleAverage (fun z => ‖h z‖ ^ 2) 0 r

lemma cont_sphere {r : ℝ} (h1 : r < 1) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h D) :
    ContinuousOn h (sphere 0 r) :=
  hh.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball h1))

lemma int_sq {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h D) :
    CircleIntegrable (fun z => ‖h z‖ ^ 2) 0 r :=
  ((cont_sphere h1 hh).norm.pow 2).circleIntegrable h0.le

lemma mean_nonneg (r : ℝ) (h : ℂ → ℂ) : 0 ≤ mean r h :=
  Real.circleAverage_nonneg_of_nonneg fun _ _ => by positivity

lemma mean_mono {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {h k : ℂ → ℂ} (hh : DifferentiableOn ℂ h D)
    (hk : DifferentiableOn ℂ k D) (e : ∀ z ∈ sphere (0 : ℂ) r, ‖h z‖ ≤ ‖k z‖) : mean r h ≤ mean r k := by
  refine Real.circleAverage_mono (int_sq h0 h1 hh) (int_sq h0 h1 hk) fun z hz => ?_
  rw [abs_of_pos h0] at hz
  exact pow_le_pow_left₀ (norm_nonneg _) (e z hz) 2

/-- Pythagoras: a constant and a function that vanishes at 0 are orthogonal. -/
lemma mean_const_add {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h D)
    (hz : h 0 = 0) (a : ℂ) : mean r (fun z => a + h z) = ‖a‖ ^ 2 + mean r h := by
  have hk : DifferentiableOn ℂ (fun z => (starRingEnd ℂ) a * h z) D := by fun_prop
  have hi : CircleIntegrable (fun z => (starRingEnd ℂ) a * h z) 0 r :=
    (cont_sphere h1 hk).circleIntegrable h0.le
  have hm : Real.circleAverage (fun z => (starRingEnd ℂ) a * h z) 0 r = 0 := by
    have hd : DiffContOnCl ℂ (fun z => (starRingEnd ℂ) a * h z) (ball 0 |r|) := by
      rw [abs_of_pos h0]
      exact (hk.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball h1))).diffContOnCl
    rw [hd.circleAverage]; simp [hz]
  have hre : Real.circleAverage (fun z => ((starRingEnd ℂ) a * h z).re) 0 r = 0 := by
    have := Complex.reCLM.circleAverage_comp_comm hi
    rw [hm] at this
    simpa [Function.comp_def] using this
  have hri : CircleIntegrable (fun z => ((starRingEnd ℂ) a * h z).re) 0 r :=
    (Complex.continuous_re.comp_continuousOn (cont_sphere h1 hk)).circleIntegrable h0.le
  have e : (fun z => ‖a + h z‖ ^ 2)
      = fun z => (‖a‖ ^ 2 + ‖h z‖ ^ 2) + (2 : ℝ) • ((starRingEnd ℂ) a * h z).re := by
    funext z
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  unfold mean
  have i1 : CircleIntegrable (fun _ : ℂ => ‖a‖ ^ 2) 0 r := circleIntegrable_const _ _ _
  have i2 : CircleIntegrable (fun z => ‖a‖ ^ 2 + ‖h z‖ ^ 2) 0 r := i1.add (int_sq h0 h1 hh)
  have i3 : CircleIntegrable (fun z => (2 : ℝ) • ((starRingEnd ℂ) a * h z).re) 0 r :=
    hri.const_fun_smul
  rw [e, Real.circleAverage_fun_add i2 i3, Real.circleAverage_fun_smul, hre,
    Real.circleAverage_fun_add i1 (int_sq h0 h1 hh), Real.circleAverage_const]
  simp

/-- Littlewood's inequality for polynomials, by induction on the degree. -/
lemma littlewood {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w D)
    (hb : ∀ z ∈ D, ‖w z‖ < 1) (hz : w 0 = 0) (N : ℕ) (a : ℕ → ℂ) :
    mean r (fun z => ∑ k ∈ range N, a k * w z ^ k) ≤ ∑ k ∈ range N, ‖a k‖ ^ 2 := by
  induction N generalizing a with
  | zero => simp [mean, Real.circleAverage_const]
  | succ N ih =>
    have hq : DifferentiableOn ℂ (fun z => ∑ k ∈ range N, a (k + 1) * w z ^ k) D := by fun_prop
    have e : (fun z => ∑ k ∈ range (N + 1), a k * w z ^ k)
        = fun z => a 0 + w z * ∑ k ∈ range N, a (k + 1) * w z ^ k := by
      funext z
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      simp only [pow_zero, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    have hwq : DifferentiableOn ℂ (fun z => w z * ∑ k ∈ range N, a (k + 1) * w z ^ k) D := hw.mul hq
    rw [e, mean_const_add h0 h1 hwq (by simp [hz]), Finset.sum_range_succ', add_comm]
    refine add_le_add_left ((mean_mono h0 h1 hwq hq fun z hz => ?_).trans (ih _)) _
    have hz : z ∈ D := by
      rw [mem_sphere_zero_iff_norm] at hz; simpa [hz] using h1
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb z hz).le

/-- Every coefficient is bounded by the mean. -/
lemma coeff_le_mean {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (n : ℕ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h D) : ‖coeff h n‖ ^ 2 * (r ^ 2) ^ n ≤ mean r h := by
  induction n generalizing h with
  | zero =>
    obtain ⟨d1, d2⟩ := split_first hh
    have := mean_const_add h0 h1 (h := fun z => z * dslope h 0 z) (by fun_prop) (by simp) (h 0)
    rw [← show h = fun z => h 0 + z * dslope h 0 z from funext d2] at this
    rw [coeff_zero, this]
    simpa using mean_nonneg r _
  | succ n ih =>
    obtain ⟨d1, d2⟩ := split_first hh
    have := mean_const_add h0 h1 (h := fun z => z * dslope h 0 z) (by fun_prop) (by simp) (h 0)
    rw [← show h = fun z => h 0 + z * dslope h 0 z from funext d2] at this
    have e : mean r (fun z => z * dslope h 0 z) = r ^ 2 * mean r (dslope h 0) := by
      unfold mean
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      refine Real.circleAverage_congr_sphere fun z hz => ?_
      rw [abs_of_pos h0, mem_sphere_zero_iff_norm] at hz
      simp [mul_pow, hz]
    rw [coeff_succ hh, this, e]
    have h5 := mul_le_mul_of_nonneg_left (ih d1) (sq_nonneg r)
    have h6 : ‖coeff (dslope h 0) n‖ ^ 2 * (r ^ 2) ^ (n + 1)
        = r ^ 2 * (‖coeff (dslope h 0) n‖ ^ 2 * (r ^ 2) ^ n) := by ring
    rw [h6]
    linarith [sq_nonneg ‖h 0‖]

/-- By the maximum principle `w` maps the open disc into itself. -/
lemma norm_lt_one {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w D) (hb : ∀ z ∈ D, ‖w z‖ ≤ 1) (hz : w 0 = 0) :
    ∀ z ∈ D, ‖w z‖ < 1 := by
  intro z hzD
  refine lt_of_le_of_ne (hb z hzD) fun h => ?_
  have := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball hw hzD (fun y hy => by simpa [h] using hb y hy) zero_mem_D
  simp [hz, h] at this

/-- **Upper bound:** `|b_n| ≤ √(n+1) max(|a_0|, …, |a_n|)`. -/
theorem upper_bound (n : ℕ) : Bound n √(n + 1) := by
  rintro f g hf hg ⟨φ, w, hφ, hw, b1, b2', w0, e⟩ M hM
  have b2 := norm_lt_one hw b2' w0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le n))
  have maps : Set.MapsTo w D D := fun z hz => by simpa using b2 z hz
  obtain ⟨k, hk, ek⟩ := taylor hf (n + 1)
  obtain ⟨hv, ev⟩ := split_first hw
  let p : ℂ → ℂ := fun z => ∑ i ∈ range (n + 1), coeff f i * w z ^ i
  have hp : DifferentiableOn ℂ p D := by unfold p; fun_prop
  have hkw : DifferentiableOn ℂ (fun z => k (w z)) D := hk.comp hw maps
  let R : ℂ → ℂ := fun z => φ z * (dslope w 0 z ^ (n + 1) * k (w z))
  have hR : DifferentiableOn ℂ R D := by unfold R; fun_prop
  have eg : ∀ z ∈ D, g z = φ z * p z + z ^ (n + 1) * R z := by
    intro z hz
    have : w z = z * dslope w 0 z := by rw [ev z, w0, zero_add]
    rw [e z hz, ek (w z)]
    have h2 : w z ^ (n + 1) = z ^ (n + 1) * dslope w 0 z ^ (n + 1) := by
      rw [← mul_pow, ← this]
    simp only [R, p, h2]; ring
  have hφp : DifferentiableOn ℂ (fun z => φ z * p z) D := hφ.mul hp
  have hzR : DifferentiableOn ℂ (fun z => z ^ (n + 1) * R z) D :=
    (differentiableOn_id.pow (n + 1)).mul hR
  have cg : coeff g n = coeff (fun z => φ z * p z) n := by
    rw [coeff_congr eg, coeff_add (analyticAt_of_D hφp) (analyticAt_of_D hzR),
      coeff_pow_mul (analyticAt_of_D hR)]
    simp
  have hS : ∑ k ∈ range (n + 1), ‖coeff f k‖ ^ 2 ≤ (n + 1) * M ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (M ^ 2) fun k hk => ?_).trans (by simp)
    exact pow_le_pow_left₀ (norm_nonneg _) (hM k (by simpa [Nat.lt_succ_iff] using hk)) 2
  have key : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖coeff g n‖ ^ 2 * (r ^ 2) ^ n ≤ (n + 1) * M ^ 2 := by
    rintro r ⟨h0, h1⟩
    rw [cg]
    refine (coeff_le_mean h0 h1 n hφp).trans (le_trans ?_ ((littlewood h0 h1 hw b2 w0 _ _).trans hS))
    refine mean_mono h0 h1 hφp hp fun z hz => ?_
    have hz : z ∈ D := by
      rw [mem_sphere_zero_iff_norm] at hz; simpa [hz] using h1
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (b1 z hz)
  have lim : ‖coeff g n‖ ^ 2 ≤ (n + 1) * M ^ 2 := by
    have ht : Filter.Tendsto (fun r : ℝ => ‖coeff g n‖ ^ 2 * (r ^ 2) ^ n) (nhdsWithin 1 (Set.Iio 1))
        (nhds (‖coeff g n‖ ^ 2 * (1 ^ 2) ^ n)) :=
      ((Continuous.tendsto (by fun_prop) 1)).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto ht (Filter.mem_of_superset
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ)) key)
    simpa using this
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow, Real.sq_sqrt (by positivity)]

/-! ### Summary -/

/-- The best constant `U_n`. -/
noncomputable def U (n : ℕ) : ℝ := sInf {C : ℝ | Bound n C}

lemma le_U {n : ℕ} {x : ℝ} (h : ∀ C, Bound n C → x ≤ C) : x ≤ U n :=
  le_csInf ⟨_, upper_bound n⟩ h

/-- **All bounds in one statement.** The best constant is larger than the conjectured one for every
`n ≥ 3`, and it lies between `√(n+1) / 2` and `√(n+1)` for every `n`. -/
theorem main (n : ℕ) : (3 ≤ n → c n < U n) ∧ √(n + 1) / 2 < U n ∧ U n ≤ √(n + 1) := by
  obtain ⟨x, hx, hC⟩ := lower_bound n
  refine ⟨fun hn => ?_, hx.trans_le (le_U hC), ?_⟩
  · obtain ⟨φ, h1, h2, h3⟩ := exists_phi hn
    exact (c_lt h3).trans_le (le_U fun C h => le_of_bound h1 h2 h)
  · exact csInf_le ⟨x, fun C h => hC C h⟩ (upper_bound n)

/-- The last exponent in the conjecture is printed as `n - 1`. This is a smaller number, so the
conjecture is false in this reading, too. -/
theorem printed_false {n : ℕ} (hn : 3 ≤ n) :
    ¬ Bound n (sSup ((fun t : ℝ => 1 + 2 * t - t ^ n - t ^ (n - 1)) '' Set.Icc 0 1)) := by
  intro h
  obtain ⟨φ, h1, h2, h3⟩ := exists_phi hn
  have h4 := le_of_bound h1 h2 h
  refine (h4.trans (csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_)).not_gt (c_lt h3)
  rintro _ ⟨t, ht, rfl⟩
  have hb : BddAbove ((fun t : ℝ => 1 + 2 * t - t ^ n - t ^ (n + 1)) '' Set.Icc 0 1) :=
    ⟨3, by rintro _ ⟨t, ht, rfl⟩; exact (U_lt_three ht.1 ht.2).le⟩
  refine le_trans ?_ (le_csSup hb ⟨t, ht, rfl⟩)
  have := pow_le_pow_of_le_one ht.1 ht.2 (show n - 1 ≤ n + 1 by omega)
  simp only
  linarith

end QuasiSub

#print axioms QuasiSub.counterexample
#print axioms QuasiSub.conjecture_false
#print axioms QuasiSub.printed_false
#print axioms QuasiSub.case_three
#print axioms QuasiSub.lower_bound
#print axioms QuasiSub.upper_bound
#print axioms QuasiSub.main
