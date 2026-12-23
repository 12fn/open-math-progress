import Mathlib

/-!
# The union of pairwise independent events: the sharp constant

Let `A i` be finitely many events with probabilities `p i`, pairwise independent, or only with
`P(A i ∩ A j) ≤ p i * p j`. For independent events the union has probability `1 - ∏ (1 - p i)`.

* `c = 2/(3(1 - exp (-2))) = 0.77101...` is the constant.
* `union_lower`: the union has more than `c * (1 - ∏ (1 - p i))`, if some `p i` is not 0.
  `union_lower_indep` is the case of pairwise independent events.
* `triple_law`, `triple_ratio_tendsto`: the example of I. Caragiannis, N. Gravin, P. Lu and
  Z. Wang (WINE 2021). The ratio of the two probabilities tends to `c`.
* `three_wise_law`, `three_wise_ratio_tendsto`: the same for three-wise independent events.
* `c_isGreatest`: `c` is the largest constant, for pairwise and for three-wise independent events.
* `max_lower`: the same constant for the expected maximum of nonnegative variables.

The proof follows `PROOF.md`; the numbers of the steps are the same.
-/
open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace PairwiseUnion
/-- The constant, `0.77101...` -/
def c : ℝ := 2 / (3 * (1 - exp (-2)))

/-! ## Numbers -/

lemma exp_neg_two : 0.13533 < exp (-2) ∧ exp (-2) < 0.13534 := by
  have h1 := exp_one_gt_d9
  have h2 := exp_one_lt_d9
  have h : exp (-2) * (exp 1) ^ 2 = 1 := by
    rw [← exp_nat_mul, ← exp_add]; norm_num
  have h0 := exp_pos (-2)
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_le_mul hc (pow_le_pow_left₀ (exp_pos 1).le h2.le 2) (by positivity)
      (by norm_num)]
  · by_contra hc
    push Not at hc
    nlinarith [mul_le_mul hc (pow_le_pow_left₀ (by norm_num) h1.le 2) (by positivity) h0.le]

lemma c_mul : c * exp (-2) = c - 2 / 3 := by
  have := exp_neg_two
  have h : (1 - exp (-2)) ≠ 0 := by linarith [this.2]
  unfold c; field_simp; ring

lemma c_bounds : 0.7710 < c ∧ c < 0.7711 := by
  obtain ⟨h1, h2⟩ := exp_neg_two
  unfold c
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- Lower bounds for `exp (-1)`, `exp (-5/4)`, `exp (-3)`, `exp (-1/2)`. -/
lemma exp_vals : 0.3678 < exp (-1) ∧ 0.2865 < exp (-(5/4)) ∧ 0.0497 < exp (-3) ∧
    0.6065 < exp (-(1/2)) := by
  have h2 := exp_one_lt_d9
  have key : ∀ (x r : ℝ) (m k : ℕ), 0 < r → m ≠ 0 → (m:ℝ) * x = -k → r ^ m * 2.7182818286 ^ k < 1 →
      r < exp x := by
    intro x r m k hr hm hx hlt
    by_contra hc
    push Not at hc
    have h : (exp x) ^ m * (exp 1) ^ k = 1 := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, hx]; simp
    have : (exp x) ^ m * (exp 1) ^ k ≤ r ^ m * 2.7182818286 ^ k :=
      mul_le_mul (pow_le_pow_left₀ (exp_pos x).le hc m) (pow_le_pow_left₀ (exp_pos 1).le h2.le k)
        (by positivity) (by positivity)
    linarith
  refine ⟨key _ _ 1 1 ?_ ?_ ?_ ?_, key _ _ 4 5 ?_ ?_ ?_ ?_, key _ _ 1 3 ?_ ?_ ?_ ?_,
    key _ _ 2 1 ?_ ?_ ?_ ?_⟩ <;> norm_num

lemma exp_vals' : exp (-(3/2)) < 0.2232 := by
  have h : exp (-(3/2)) ^ 2 * (exp 1) ^ 3 = 1 := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; norm_num
  by_contra hc
  push Not at hc
  have : (0.2232:ℝ) ^ 2 * 2.7182818283 ^ 3 ≤ exp (-(3/2)) ^ 2 * (exp 1) ^ 3 :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hc 2)
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3) (by positivity) (by positivity)
  norm_num at this h
  linarith

/-- The tangent line of `exp (-S)` at `a` lies below the graph. -/
lemma tangent (a S : ℝ) : exp (-a) * (1 + a - S) ≤ exp (-S) := by
  have h := add_one_le_exp (a - S)
  have : exp (-S) = exp (-a) * exp (a - S) := by rw [← exp_add]; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

/-- The tangent line with numbers. -/
lemma tangent_num {r a S : ℝ} (h0 : 0 ≤ r) (h : r < exp (-a)) (hS : S ≤ 1 + a) :
    0.7710 * r * (1 + a - S) ≤ c * exp (-S) := by
  have hc := c_bounds.1
  have h1 : 0.7710 * r ≤ c * exp (-a) := mul_le_mul hc.le h.le h0 (by linarith)
  calc 0.7710 * r * (1 + a - S) ≤ c * exp (-a) * (1 + a - S) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
    _ = c * (exp (-a) * (1 + a - S)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tangent a S) (by linarith)

/-- The tangent line at 2. The factor is `c * exp (-2) = c - 2/3`. -/
lemma tangent_two (S : ℝ) : (c - 2 / 3) * (3 - S) ≤ c * exp (-S) := by
  have hc := c_bounds.1
  have := mul_le_mul_of_nonneg_left (tangent 2 S) (show 0 ≤ c by linarith)
  rw [← c_mul]; linarith

/-! ## Steps (3) to (5): one variable -/

/-- `k` and `κ` are a good choice for the sum `S`: step (3) of the page. -/
def Good (S : ℝ) (k : ℕ) (κ : ℝ) : Prop :=
  1 ≤ k ∧ 1 / ((k:ℝ) * (k + 1)) ≤ κ ∧ κ * (k * (k - 1)) ≤ 1 ∧ c * exp (-S) ≤ κ ∧
  0 ≤ S / k + κ * ((k - 1) * S - S ^ 2) - c + c * exp (-S) ∧
  (0 < S / k + κ * ((k - 1) * S - S ^ 2) - c + c * exp (-S) ∨ c * exp (-S) < κ)

lemma good_one {S : ℝ} (hS : 0 < S) (hS1 : S ≤ 1) : ∃ κ, Good S 1 κ := by
  obtain ⟨c1, c2⟩ := c_bounds
  obtain ⟨e1, e54, e3, e12⟩ := exp_vals
  rcases le_total (1/2) (c * exp (-S)) with hy2 | hy2
  · have t := mul_le_mul_of_nonneg_left (tangent 0 S) (show 0 ≤ c by linarith)
    have key : 0 < S - c + c * exp (-S) * (1 - S ^ 2) := by
      norm_num at t
      have : c * (1 - S) * (1 - S ^ 2) ≤ c * exp (-S) * (1 - S ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
      have h5 : 0 < S * (1 - c * (1 + S - S ^ 2)) := by
        apply mul_pos hS
        nlinarith [sq_nonneg (S - 1/2)]
      nlinarith
    refine ⟨_, le_rfl, by norm_num; linarith, by norm_num, le_rfl, ?_, Or.inl ?_⟩ <;>
    · norm_num
      nlinarith
  · have hlow : 2/5 < S := by
      by_contra hc
      push Not at hc
      have := tangent_num (by norm_num) e12 (S := S) (by linarith)
      nlinarith
    have t := tangent_num (by norm_num) e1 (S := S) (by linarith)
    have key : 0 < S - S ^ 2 / 2 - c + c * exp (-S) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hS1) (sub_nonneg.2 hlow.le)]
    refine ⟨1/2, le_rfl, by norm_num, by norm_num, hy2, ?_, Or.inl ?_⟩ <;>
    · norm_num
      nlinarith

lemma good_two {S : ℝ} (hS1 : 1 ≤ S) (hS2 : S ≤ 2) : ∃ κ, Good S 2 κ := by
  obtain ⟨c1, c2⟩ := c_bounds
  obtain ⟨e1, e54, e3, e12⟩ := exp_vals
  have t2 := tangent_two S
  rcases le_or_gt (1/6) (c * exp (-S)) with hy6 | hy6
  · have yhalf : c * exp (-S) ≤ 1/2 := by
      have : exp (-S) ≤ exp (-1) := exp_le_exp.2 (by linarith)
      have h1 : exp (-1) < 0.5 := by
        have := exp_one_gt_d9
        have h : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
        nlinarith [exp_pos (-1)]
      nlinarith [exp_pos (-S)]
    have t := tangent_num (by norm_num) e54 (S := S) (by linarith)
    have key : 0 < S / 2 - c + c * exp (-S) * (1 + S - S ^ 2) := by
      rcases le_total 0 (1 + S - S ^ 2) with hs | hs
      · have h1 := mul_le_mul_of_nonneg_right t hs
        nlinarith [mul_nonneg (sub_nonneg.2 hS1) (sq_nonneg (S - 1 - 1/8))]
      · have hS16 : 8/5 ≤ S := by nlinarith
        have y2 : c * exp (-S) < 0.173 := by
          have h0 : exp (-S) ≤ exp (-(3/2)) := exp_le_exp.2 (by linarith)
          have h1 := exp_vals'
          nlinarith [exp_pos (-S)]
        nlinarith
    refine ⟨_, by norm_num, by norm_num; linarith, by norm_num; linarith, le_rfl, ?_,
      Or.inl ?_⟩ <;>
    · norm_num
      linarith
  · have h75 : 7/5 ≤ S := by
      by_contra hc
      push Not at hc
      nlinarith
    refine ⟨1/6, by norm_num, by norm_num, by norm_num, hy6.le, ?_, Or.inr hy6⟩
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.2 hS2) (sub_nonneg.2 h75)]

lemma good_three {S : ℝ} (hS2 : 2 < S) (hS3 : S ≤ 3) : ∃ κ, Good S 3 κ := by
  obtain ⟨c1, c2⟩ := c_bounds
  obtain ⟨e1, e54, e3, e12⟩ := exp_vals
  have t2 := tangent_two S
  have ym : c * exp (-S) ≤ c - 2 / 3 := by
    rw [← c_mul]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by linarith)
  have ht : 0 < S - 2 := by linarith
  rcases le_or_gt (1/12) (c * exp (-S)) with hy12 | hy12
  · have key : 0 < S / 3 - c + c * exp (-S) * (1 + 2 * S - S ^ 2) := by
      rcases le_total 0 (1 + 2 * S - S ^ 2) with hs | hs
      · have h1 := mul_le_mul_of_nonneg_right t2 hs
        have h2 : 0 < (S - 2) * (1 / 3 - (c - 2 / 3) * (3 - (S - 2) - (S - 2) ^ 2)) := by
          apply mul_pos ht
          nlinarith
        nlinarith
      · have h1 := mul_le_mul_of_nonpos_right ym hs
        have h2 : 0 < (S - 2) * (1 / 3 - (c - 2 / 3) * (2 + (S - 2))) := by
          apply mul_pos ht
          nlinarith
        nlinarith
    refine ⟨_, by norm_num, by norm_num; linarith, by norm_num; linarith, le_rfl, ?_,
      Or.inl ?_⟩ <;>
    · norm_num
      linarith
  · refine ⟨1/12, by norm_num, by norm_num, by norm_num, hy12.le, ?_, Or.inr hy12⟩
    norm_num
    rcases le_total S (5/2) with hs | hs
    · have h2 : 0 ≤ (S - 2) * (1 / 6 - (S - 2) / 12 - (c - 2 / 3)) := by
        apply mul_nonneg ht.le
        linarith
      nlinarith
    · have t := tangent_num (by norm_num) e3 (S := S) (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 hS3) (sub_nonneg.2 hs)]

lemma good_four {S : ℝ} (hS3 : 3 ≤ S) (hS4 : S ≤ 4) : ∃ κ, Good S 4 κ := by
  obtain ⟨c1, c2⟩ := c_bounds
  obtain ⟨e1, e54, e3, e12⟩ := exp_vals
  have t := tangent_num (by norm_num) e3 (S := S) (by linarith)
  have y4 : c * exp (-S) < 1/20 := by
    have h1 : exp (-S) ≤ exp (-2) * exp (-1) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    have h2 := exp_neg_two
    have h3 : exp (-1) < 0.4 := by
      have := exp_one_gt_d9
      have h : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_pos (-1)]
    nlinarith [exp_pos (-S), exp_pos (-1)]
  refine ⟨1/20, by norm_num, by norm_num, by norm_num, y4.le, ?_, Or.inr y4⟩
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.2 hS3) (sub_nonneg.2 hS4)]

/-- Steps (3) to (5) of the page. `P` is any number that satisfies all the bounds (2). -/
lemma core {P S Q : ℝ} (hS : 0 < S) (hQ : 0 < Q)
    (h : ∀ k : ℕ, 1 ≤ k → ∀ κ : ℝ, 1 / ((k:ℝ) * (k + 1)) ≤ κ → κ * (k * (k - 1)) ≤ 1 →
      S / k + κ * ((k - 1) * S - S ^ 2 + Q) ≤ P) :
    c - c * exp (-S) * (1 - Q) < P ∨ c < P := by
  by_cases h4 : 4 < S
  · right
    have hk := Nat.le_ceil S
    have hk' := Nat.ceil_lt_add_one hS.le
    set k := ⌈S⌉₊
    have k5 : 5 ≤ k := by
      have : (4:ℝ) < k := by linarith
      exact_mod_cast this
    have k5' : (5:ℝ) ≤ k := by exact_mod_cast k5
    have := h k (by omega) (1 / ((k:ℝ) * (k + 1))) le_rfl (by
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith)
    have h2 : (4:ℝ) / 5 ≤ S / k + 1 / ((k:ℝ) * (k + 1)) * ((k - 1) * S - S ^ 2) := by
      have e : S / k + 1 / ((k:ℝ) * (k + 1)) * ((k - 1) * S - S ^ 2)
        = S * (2 * k - S) / (k * (k + 1)) := by field_simp; ring
      rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hk'.le)]
    have h3 : 0 < 1 / ((k:ℝ) * (k + 1)) * Q := by positivity
    have := c_bounds.2
    linarith
  left
  push Not at h4
  have : ∃ k κ, Good S k κ := by
    rcases le_total S 1 with h1 | h1
    · exact ⟨1, good_one hS h1⟩
    rcases le_or_gt S 2 with h2 | h2
    · exact ⟨2, good_two h1 h2⟩
    rcases le_total S 3 with h3 | h3
    · exact ⟨3, good_three h2 h3⟩
    · exact ⟨4, good_four h3 h4⟩
  obtain ⟨k, κ, hk, h1, h2, h3, h4, h5⟩ := this
  have := h k hk κ h1 h2
  rcases h5 with h5 | h5
  · nlinarith [mul_nonneg (sub_nonneg.2 h3) hQ.le]
  · nlinarith [mul_pos (sub_pos.2 h5) hQ]

/-! ## Steps (1) and (2): from the events to the numbers -/

section lower
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : ι → Set Ω}

/-- Step (2) for one outcome: `z` of the events happen. -/
lemma pointwise_bound (k : ℕ) (hk : 1 ≤ k) (κ : ℝ) (h1 : 1 / ((k:ℝ) * (k + 1)) ≤ κ)
    (h2 : κ * (k * (k - 1)) ≤ 1) (z : ℕ) :
    (1 / k + κ * k) * z - κ * (z:ℝ) ^ 2 ≤ 1 := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have e : 1 - ((1 / k + κ * k) * z - κ * (z:ℝ) ^ 2) = (k - z) * (1 - κ * (k * z)) / k := by
    field_simp; ring
  have : 0 ≤ ((k:ℝ) - z) * (1 - κ * (k * z)) := by
    have hκ : 0 < κ := lt_of_lt_of_le (by positivity) h1
    rcases lt_trichotomy z k with h | h | h
    · have h' : (z:ℝ) + 1 ≤ k := by exact_mod_cast h
      apply mul_nonneg (by linarith)
      have : κ * (k * z) ≤ κ * (k * (k - 1)) := by gcongr; linarith
      linarith
    · simp [h]
    · have h' : (k:ℝ) + 1 ≤ z := by exact_mod_cast h
      apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
      have h3 : κ * (k * (k + 1)) ≤ κ * (k * z) := by gcongr
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
  have h3 := div_nonneg this hk0.le
  linarith

/-- Step (2). -/
lemma dawson_sankoff (hA : ∀ i, MeasurableSet (A i))
    (hneg : ∀ i j, i ≠ j → μ.real (A i ∩ A j) ≤ μ.real (A i) * μ.real (A j))
    (k : ℕ) (hk : 1 ≤ k) (κ : ℝ) (h1 : 1 / ((k:ℝ) * (k + 1)) ≤ κ)
    (h2 : κ * (k * (k - 1)) ≤ 1) :
    (∑ i, μ.real (A i)) / k + κ * ((k - 1) * (∑ i, μ.real (A i)) - (∑ i, μ.real (A i)) ^ 2
      + ∑ i, μ.real (A i) ^ 2) ≤ μ.real (⋃ i, A i) := by
  classical
  have hκ : 0 < κ := lt_of_lt_of_le (by
    have : (0:ℝ) < k := by exact_mod_cast hk
    positivity) h1
  have hU : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  let f : ι → Ω → ℝ := fun i => (A i).indicator 1
  have hf : ∀ i, Integrable (f i) μ := fun i => (integrable_const (1:ℝ)).indicator (hA i)
  have hff : ∀ i j, (fun ω => f i ω * f j ω) = (A i ∩ A j).indicator 1 := by
    intro i j; ext ω
    by_cases h : ω ∈ A i <;> by_cases h' : ω ∈ A j <;> simp [f, h, h']
  have hfi : ∀ i j, Integrable (fun ω => f i ω * f j ω) μ := by
    intro i j; rw [hff]; exact (integrable_const (1:ℝ)).indicator ((hA i).inter (hA j))
  have hsq : ∀ ω, (∑ i, f i ω) ^ 2 = ∑ i, ∑ j, f i ω * f j ω := by
    intro ω; rw [sq, Finset.sum_mul_sum]
  have I1 : ∫ ω, ∑ i, f i ω ∂μ = ∑ i, μ.real (A i) := by
    rw [integral_finsetSum _ (fun i _ => hf i)]
    exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hA i)
  have I2 : ∫ ω, (∑ i, f i ω) ^ 2 ∂μ = ∑ i, ∑ j, μ.real (A i ∩ A j) := by
    simp_rw [hsq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hfi i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hfi i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hff, integral_indicator_one ((hA i).inter (hA j))]
  have J1 : Integrable (fun ω => ∑ i, f i ω) μ := integrable_finsetSum _ fun i _ => hf i
  have J2 : Integrable (fun ω => (∑ i, f i ω) ^ 2) μ := by
    simp_rw [hsq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hfi i j
  have main : (1 / k + κ * k) * ∑ i, μ.real (A i) - κ * ∑ i, ∑ j, μ.real (A i ∩ A j)
      ≤ μ.real (⋃ i, A i) := by
    rw [← I1, ← I2, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (J1.const_mul _) (J2.const_mul _), ← integral_indicator_one hU]
    refine integral_mono ((J1.const_mul _).sub (J2.const_mul _))
      ((integrable_const (1:ℝ)).indicator hU) fun ω => ?_
    have hz : ∑ i, f i ω = ((Finset.univ.filter fun i => ω ∈ A i).card : ℝ) := by
      simp [f, Set.indicator_apply]
    simp only [hz]
    by_cases hω : ω ∈ ⋃ i, A i
    · rw [Set.indicator_of_mem hω]
      exact pointwise_bound k hk κ h1 h2 _
    · rw [Set.indicator_of_notMem hω]
      have : (Finset.univ.filter fun i => ω ∈ A i) = ∅ := by
        ext i; simpa using fun h => hω (Set.mem_iUnion.2 ⟨i, h⟩)
      simp [this]
  have pairs : ∑ i, ∑ j, μ.real (A i ∩ A j) ≤
      (∑ i, μ.real (A i)) ^ 2 + ∑ i, μ.real (A i) - ∑ i, μ.real (A i) ^ 2 := by
    calc ∑ i, ∑ j, μ.real (A i ∩ A j) ≤ ∑ i, ∑ j, (μ.real (A i) * μ.real (A j)
          + if i = j then μ.real (A i) - μ.real (A i) ^ 2 else 0) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases h : i = j
          · subst h; simp; nlinarith
          · simpa [h] using hneg i j h
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
            Finset.sum_sub_distrib, sq (∑ i, μ.real (A i)), Finset.sum_mul_sum]
          ring
  refine le_trans (le_trans (le_of_eq ?_) (sub_le_sub_left
    (mul_le_mul_of_nonneg_left pairs hκ.le) ((1 / k + κ * k) * ∑ i, μ.real (A i)))) main
  ring

/-- Step (1). -/
lemma prod_lower {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    exp (-∑ i, p i) * (1 - ∑ i, p i ^ 2) ≤ ∏ i, (1 - p i) := by
  have hw : ∀ s : Finset ι, 1 - ∑ i ∈ s, p i ^ 2 ≤ ∏ i ∈ s, (1 - p i ^ 2) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have h2 : ∏ i ∈ s, (1 - p i ^ 2) ≤ 1 :=
        Finset.prod_le_one (fun i _ => by nlinarith [h0 i, h1 i]) fun i _ => by nlinarith [h0 i]
      nlinarith [sq_nonneg (p a)]
  calc exp (-∑ i, p i) * (1 - ∑ i, p i ^ 2)
      ≤ exp (-∑ i, p i) * ∏ i, (1 - p i ^ 2) :=
        mul_le_mul_of_nonneg_left (hw _) (exp_pos _).le
    _ = ∏ i, exp (-p i) * (1 - p i ^ 2) := by
        rw [Finset.prod_mul_distrib, ← exp_sum, Finset.sum_neg_distrib]
    _ ≤ _ := by
        refine Finset.prod_le_prod (fun i _ => mul_nonneg (exp_pos _).le
          (by nlinarith [h0 i, h1 i])) fun i _ => ?_
        have h := add_one_le_exp (p i)
        have e : exp (-p i) * exp (p i) = 1 := by rw [← exp_add]; simp
        have h3 : exp (-p i) * (1 + p i) ≤ 1 := by
          nlinarith [exp_pos (-p i)]
        nlinarith [h1 i]

/-- **The lower bound, strict.** If the pairs satisfy `P(A i ∩ A j) ≤ P(A i) P(A j)` and one
event has positive probability, then the union has more than `c` times the probability that it
would have for independent events. -/
theorem union_lower (hA : ∀ i, MeasurableSet (A i))
    (hneg : ∀ i j, i ≠ j → μ.real (A i ∩ A j) ≤ μ.real (A i) * μ.real (A j))
    (hpos : ∃ i, μ.real (A i) ≠ 0) :
    c * (1 - ∏ i, (1 - μ.real (A i))) < μ.real (⋃ i, A i) := by
  have hc := c_bounds.1
  obtain ⟨i, hi⟩ := hpos
  have hi' : 0 < μ.real (A i) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hi)
  have hS : 0 < ∑ i, μ.real (A i) :=
    Finset.sum_pos' (fun _ _ => measureReal_nonneg) ⟨i, Finset.mem_univ i, hi'⟩
  have hQ : 0 < ∑ i, μ.real (A i) ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have h1 : ∀ i, μ.real (A i) ≤ 1 := fun i => measureReal_le_one
  rcases core hS hQ (dawson_sankoff hA hneg) with h | h
  · have := mul_le_mul_of_nonneg_left (prod_lower (fun i => measureReal_nonneg) h1)
      (show 0 ≤ c by linarith)
    nlinarith
  · have : 0 ≤ ∏ i, (1 - μ.real (A i)) := Finset.prod_nonneg fun i _ => sub_nonneg.2 (h1 i)
    nlinarith

/-- The lower bound without a condition on the probabilities. -/
theorem union_lower_le (hA : ∀ i, MeasurableSet (A i))
    (hneg : ∀ i j, i ≠ j → μ.real (A i ∩ A j) ≤ μ.real (A i) * μ.real (A j)) :
    c * (1 - ∏ i, (1 - μ.real (A i))) ≤ μ.real (⋃ i, A i) := by
  by_cases h : ∃ i, μ.real (A i) ≠ 0
  · exact (union_lower hA hneg h).le
  · push Not at h
    simp [h]

/-- The lower bound for pairwise independent events. -/
theorem union_lower_indep (hA : ∀ i, MeasurableSet (A i))
    (hind : Pairwise fun i j => IndepSet (A i) (A j) μ) (hpos : ∃ i, μ.real (A i) ≠ 0) :
    c * (1 - ∏ i, (1 - μ.real (A i))) < μ.real (⋃ i, A i) := by
  refine union_lower hA (fun i j hij => le_of_eq ?_) hpos
  simp only [measureReal_def, (hind hij).measure_inter_eq_mul, ENNReal.toReal_mul]

end lower

/-! ## The examples -/

/-- `k`-wise independence of events: the product formula for all families of at most `k` events. -/
def KWiseIndep {Ω ι : Type*} [MeasurableSpace Ω] (k : ℕ) (A : ι → Set Ω) (μ : Measure Ω) : Prop :=
  ∀ s : Finset ι, s.card ≤ k → μ.real (⋂ i ∈ s, A i) = ∏ i ∈ s, μ.real (A i)

/-- For `k ≥ 2` this contains pairwise independence. -/
lemma KWiseIndep.pairwise {Ω ι : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 2 ≤ k) {A : ι → Set Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hA : ∀ i, MeasurableSet (A i))
    (h : KWiseIndep k A μ) : Pairwise fun i j => IndepSet (A i) (A j) μ := by
  classical
  intro i j hij
  rw [indepSet_iff_measure_inter_eq_mul (hA i) (hA j) μ]
  have := h {i, j} ((Finset.card_le_two).trans hk)
  rw [Finset.prod_pair hij] at this
  have e : (⋂ l ∈ ({i, j} : Finset ι), A l) = A i ∩ A j := by simp
  rw [e] at this
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul]
  exact this

section law
open Finset

/-- An outcome is the set of the events that happen. All sets of outcomes are measurable. -/
local instance (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤

/-- The event with the number `i`. -/
def ev (n : ℕ) (i : Fin n) : Set (Finset (Fin n)) := {u | i ∈ u}

/-- Weight `a` for every set of three, `b` for the full set, `r` for the empty set. -/
def weight (n : ℕ) (a b r : ℝ) (u : Finset (Fin n)) : ℝ :=
  (if u.card = 3 then a else 0) + (if u = univ then b else 0) + (if u = ∅ then r else 0)

/-- The probability measure with these weights. -/
def law (n : ℕ) (a b r : ℝ) : Measure (Finset (Fin n)) :=
  ∑ u, ENNReal.ofReal (weight n a b r u) • Measure.dirac u

variable {n : ℕ} {a b r : ℝ}

lemma law_real (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (T : Finset (Fin n) → Prop)
    [DecidablePred T] : (law n a b r).real {u | T u} = ∑ u with T u, weight n a b r u := by
  have hw : ∀ u, 0 ≤ weight n a b r u := fun u => by unfold weight; positivity
  rw [measureReal_def, law, Measure.finsetSum_apply, ENNReal.toReal_sum ?_,
    Finset.sum_filter]
  swap
  · intro u _
    simp only [Measure.smul_apply, smul_eq_mul]
    finiteness
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : T u <;> simp [h, hw u]

lemma law_univ (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (h : n.choose 3 * a + b + r = 1) :
    IsProbabilityMeasure (law n a b r) := by
  constructor
  have := law_real ha hb hr (fun _ : Finset (Fin n) => True)
  have h2 : ∑ u : Finset (Fin n), weight n a b r u = 1 := by
    simp only [weight, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← h]
    congr
    have : (univ.filter fun u : Finset (Fin n) => u.card = 3) = powersetCard 3 univ := by
      ext u; simp
    rw [this, card_powersetCard, card_univ, Fintype.card_fin]
  simp only [Finset.filter_true, h2, Set.ofPred_true, measureReal_def] at this
  rwa [ENNReal.toReal_eq_one_iff] at this

/-- The probability that all events in `s` happen. -/
lemma law_inter (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (s : Finset (Fin n)) (h1 : 1 ≤ s.card)
    (h3 : s.card ≤ 3) :
    (law n a b r).real (⋂ i ∈ s, ev n i) = (n - s.card).choose (3 - s.card) * a + b := by
  have e : (⋂ i ∈ s, ev n i) = {u | s ⊆ u} := by
    ext u; simp [ev, Finset.subset_iff]
  rw [e, law_real ha hb hr]
  have hne : s ≠ ∅ := by rintro rfl; simp at h1
  simp only [weight, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and, subset_univ,
    if_true, subset_empty, hne, if_false, add_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
  congr
  have : (univ.filter fun u : Finset (Fin n) => s ⊆ u ∧ u.card = 3)
      = (powersetCard 3 univ).filter (s ⊆ ·) := by
    ext u; simp [and_comm]
  rw [this, card_filter_powersetCard_subset s univ 3 (subset_univ _) h3, card_univ,
    Fintype.card_fin]

/-- The probability that at least one event happens. -/
lemma law_union (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (law n a b r).real (⋃ i, ev n i) = n.choose 3 * a + b := by
  have e : (⋃ i, ev n i) = {u : Finset (Fin n) | u ≠ ∅} := by
    ext u; simp [ev, Finset.eq_empty_iff_forall_notMem]
  have hne : (univ : Finset (Fin n)) ≠ ∅ := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact univ_nonempty.ne_empty
  rw [e, law_real ha hb hr]
  simp only [weight, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and, ne_eq,
    not_true_eq_false, if_false, add_zero, hne, not_false_eq_true, if_true]
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter]
  congr
  have : (univ.filter fun u : Finset (Fin n) => u ≠ ∅ ∧ u.card = 3) = powersetCard 3 univ := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, and_iff_right_iff_imp]
    rintro h rfl
    simp at h
  rw [this, card_powersetCard, card_univ, Fintype.card_fin]

lemma ev_real (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (i : Fin n) :
    (law n a b r).real (ev n i) = (n - 1).choose 2 * a + b := by
  have := law_inter ha hb hr {i} (by simp) (by simp)
  simpa using this

lemma choose_two' (m : ℕ) : ((m + 2).choose 2 : ℝ) = (m + 2) * (m + 1) / 2 := by
  rw [Nat.cast_choose_two]; push_cast; ring

lemma choose_three' (m : ℕ) : ((m + 3).choose 3 : ℝ) = (m + 3) * (m + 2) * (m + 1) / 6 := by
  have h := Nat.add_one_mul_choose_eq (m + 2) 2
  have h' : ((m:ℝ) + 2 + 1) * ((m + 2).choose 2 : ℝ) = ((m + 3).choose 3 : ℝ) * (2 + 1) := by
    exact_mod_cast h
  rw [choose_two'] at h'
  linarith

/-- **The example of Caragiannis, Gravin, Lu and Wang** (2021), for `n = m + 3 ≥ 3` events.
With probability `2n/(3(n-1))` three events happen, any three with the same chance; otherwise
none. Each event has probability `2/(n-1)`, and the events are pairwise independent. -/
theorem triple_law (m : ℕ) : ∃ μ : Measure (Finset (Fin (m + 3))), IsProbabilityMeasure μ ∧
    (∀ i, μ.real (ev (m + 3) i) = 2 / (m + 2)) ∧
    (Pairwise fun i j => IndepSet (ev (m + 3) i) (ev (m + 3) j) μ) ∧
    μ.real (⋃ i, ev (m + 3) i) = 2 * (m + 3) / (3 * (m + 2)) := by
  set a : ℝ := 4 / ((m + 2) ^ 2 * (m + 1)) with ha'
  have ha : 0 ≤ a := by positivity
  have hr : (0:ℝ) ≤ m / (3 * (m + 2)) := by positivity
  have hp := law_univ (n := m + 3) ha le_rfl hr (by rw [choose_three', ha']; field_simp; ring)
  have h1 : ∀ i, (law (m + 3) a 0 (m / (3 * (m + 2)))).real (ev (m + 3) i) = 2 / (m + 2) := by
    intro i
    rw [ev_real ha le_rfl hr, show m + 3 - 1 = m + 2 by omega, choose_two', ha']
    field_simp; ring
  refine ⟨law (m + 3) a 0 (m / (3 * (m + 2))), hp, h1, ?_, ?_⟩
  · refine KWiseIndep.pairwise (k := 2) le_rfl (fun _ => MeasurableSpace.measurableSet_top) ?_
    intro s hs
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · rw [card_eq_zero] at h0; subst h0; simp
    rw [law_inter ha le_rfl hr s h0 (by omega), prod_congr rfl fun i _ => h1 i, prod_const]
    interval_cases s.card
    · rw [show m + 3 - 1 = m + 2 by omega, choose_two', ha']; field_simp; ring
    · rw [show m + 3 - 2 = m + 1 by omega, show 3 - 2 = 1 from rfl, Nat.choose_one_right, ha']
      push_cast; field_simp; ring
  · rw [law_union (by omega) ha le_rfl hr, choose_three', ha']; field_simp; ring

/-- **A three-wise independent example**, for `n = m + 5 ≥ 5` events. Every three events happen
together, and nothing else, with probability `4(n-4)/((n-2)^3(n-3))`; all `n` happen with
probability `4/((n-2)^2(n-3))`; otherwise none. Each event has probability `2/(n-2)`. -/
theorem three_wise_law (m : ℕ) : ∃ μ : Measure (Finset (Fin (m + 5))), IsProbabilityMeasure μ ∧
    (∀ i, μ.real (ev (m + 5) i) = 2 / (m + 3)) ∧ KWiseIndep 3 (ev (m + 5)) μ ∧
    μ.real (⋃ i, ev (m + 5) i) = 1 - (m + 1) ^ 2 / (3 * (m + 3) ^ 2) := by
  set a : ℝ := 4 * (m + 1) / ((m + 3) ^ 3 * (m + 2)) with ha'
  set b : ℝ := 4 / ((m + 3) ^ 2 * (m + 2)) with hb'
  set r : ℝ := (m + 1) ^ 2 / (3 * (m + 3) ^ 2) with hr'
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hr : 0 ≤ r := by positivity
  have c3 : ((m + 5).choose 3 : ℝ) = (m + 5) * (m + 4) * (m + 3) / 6 := by
    have := choose_three' (m + 2); push_cast at this; rw [this]; ring
  have c2 : ((m + 4).choose 2 : ℝ) = (m + 4) * (m + 3) / 2 := by
    have := choose_two' (m + 2); push_cast at this; rw [this]; ring
  have total : ((m + 5).choose 3 : ℝ) * a + b + r = 1 := by
    rw [c3, ha', hb', hr']; field_simp; ring
  have hp := law_univ ha hb hr total
  have h1 : ∀ i, (law (m + 5) a b r).real (ev (m + 5) i) = 2 / (m + 3) := by
    intro i
    rw [ev_real ha hb hr, show m + 5 - 1 = m + 4 by omega, c2, ha', hb']
    field_simp; ring
  refine ⟨law (m + 5) a b r, hp, h1, ?_, ?_⟩
  · intro s hs
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · rw [card_eq_zero] at h0; subst h0; simp
    rw [law_inter ha hb hr s h0 hs, prod_congr rfl fun i _ => h1 i, prod_const]
    interval_cases s.card
    · rw [show m + 5 - 1 = m + 4 by omega, c2, ha', hb']; field_simp; ring
    · rw [show m + 5 - 2 = m + 3 by omega, show 3 - 2 = 1 from rfl, Nat.choose_one_right, ha', hb']
      push_cast; field_simp; ring
    · rw [show 3 - 3 = 0 from rfl, Nat.choose_zero_right, ha', hb']
      push_cast; field_simp; ring
  · rw [law_union (by omega) ha hb hr]; linarith

end law

/-! ## The constant is sharp -/

open Filter Topology

lemma tendsto_inv_shift (j : ℕ) : Tendsto (fun m : ℕ => ((m:ℝ) + j)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma tendsto_none (j i : ℕ) :
    Tendsto (fun m : ℕ => 1 - (1 - 2 / ((m:ℝ) + j)) ^ (m + j + i)) atTop (𝓝 (1 - exp (-2))) := by
  have h1 : Tendsto (fun m : ℕ => (1 + (-2) / ((m + j : ℕ):ℝ)) ^ (m + j)) atTop (𝓝 (exp (-2))) :=
    (Real.tendsto_one_add_div_pow_exp (-2)).comp (tendsto_add_atTop_nat j)
  have h2 : Tendsto (fun m : ℕ => (1 - 2 * ((m:ℝ) + j)⁻¹) ^ i) atTop (𝓝 ((1 - 2 * 0) ^ i)) :=
    (tendsto_const_nhds.sub ((tendsto_inv_shift j).const_mul 2)).pow i
  have h3 := tendsto_const_nhds (x := (1:ℝ)).sub (h1.mul h2)
  simp only [mul_zero, sub_zero, one_pow, mul_one] at h3
  refine h3.congr fun m => ?_
  rw [pow_add _ (m + j) i]
  push_cast
  simp only [div_eq_mul_inv, neg_mul, ← sub_eq_add_neg]

/-- In the example of 2021 the ratio of the two probabilities tends to `c`. -/
theorem triple_ratio_tendsto : Tendsto (fun m : ℕ => (2 * ((m:ℝ) + 3) / (3 * (m + 2))) /
    (1 - (1 - 2 / ((m:ℝ) + 2)) ^ (m + 3))) atTop (𝓝 c) := by
  have h1 : Tendsto (fun m : ℕ => 2 / 3 * (1 + ((m:ℝ) + (2:ℕ))⁻¹)) atTop (𝓝 (2 / 3 * (1 + 0))) :=
    (tendsto_const_nhds.add (tendsto_inv_shift 2)).const_mul _
  have h := h1.div (tendsto_none 2 1) (by linarith [exp_neg_two.2])
  have e : 2 / 3 * (1 + 0) / (1 - exp (-2)) = c := by unfold c; rw [← div_div]; ring
  rw [e] at h
  refine h.congr fun m => ?_
  simp only [Pi.div_apply]
  push_cast
  congr 1
  field_simp; ring

/-- The same for the three-wise independent example. -/
theorem three_wise_ratio_tendsto : Tendsto (fun m : ℕ => (1 - ((m:ℝ) + 1) ^ 2 / (3 * (m + 3) ^ 2)) /
    (1 - (1 - 2 / ((m:ℝ) + 3)) ^ (m + 5))) atTop (𝓝 c) := by
  have h1 : Tendsto (fun m : ℕ => 1 - 1 / 3 * (1 - 2 * ((m:ℝ) + (3:ℕ))⁻¹) ^ 2) atTop
      (𝓝 (1 - 1 / 3 * (1 - 2 * 0) ^ 2)) :=
    tendsto_const_nhds.sub (((tendsto_const_nhds.sub
      ((tendsto_inv_shift 3).const_mul 2)).pow 2).const_mul _)
  have h := h1.div (tendsto_none 3 2) (by linarith [exp_neg_two.2])
  have e : (1 - 1 / 3 * (1 - 2 * 0) ^ 2) / (1 - exp (-2)) = c := by
    unfold c; rw [← div_div]; norm_num
  rw [e] at h
  refine h.congr fun m => ?_
  simp only [Pi.div_apply]
  push_cast
  congr 1
  field_simp; ring

/-- **No larger constant works, not even for three-wise independent events.** -/
theorem sharp {C : ℝ} (hC : c < C) : ∃ (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω)
    (μ : Measure Ω) (A : Fin n → Set Ω), IsProbabilityMeasure μ ∧ (∀ i, MeasurableSet (A i)) ∧
    KWiseIndep 3 A μ ∧ μ.real (⋃ i, A i) < C * (1 - ∏ i, (1 - μ.real (A i))) := by
  obtain ⟨m, hm⟩ := (three_wise_ratio_tendsto.eventually_lt_const hC).exists
  obtain ⟨μ, hμ, h1, h3, hU⟩ := three_wise_law m
  refine ⟨m + 5, _, ⊤, μ, ev (m + 5), hμ, fun _ => MeasurableSpace.measurableSet_top, h3, ?_⟩
  have hpos : 0 < 1 - (1 - 2 / ((m:ℝ) + 3)) ^ (m + 5) := by
    have h0 : 0 ≤ 1 - 2 / ((m:ℝ) + 3) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have h1 : 1 - 2 / ((m:ℝ) + 3) < 1 := by
      have : 0 < 2 / ((m:ℝ) + 3) := by positivity
      linarith
    linarith [pow_lt_one₀ h0 h1 (show m + 5 ≠ 0 by omega)]
  rw [div_lt_iff₀ hpos] at hm
  rw [hU, Finset.prod_congr rfl fun i _ => by rw [h1 i], Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact hm

/-- `C` is a valid constant for `k`-wise independent events. -/
def Valid (k : ℕ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A : Fin n → Set Ω),
    IsProbabilityMeasure μ → (∀ i, MeasurableSet (A i)) → KWiseIndep k A μ →
    C * (1 - ∏ i, (1 - μ.real (A i))) ≤ μ.real (⋃ i, A i)

/-- **Main theorem.** `c = 2/(3(1 - exp (-2)))` is the largest valid constant for pairwise
independent events, and also for three-wise independent events. -/
theorem c_isGreatest : IsGreatest {C | Valid 2 C} c ∧ IsGreatest {C | Valid 3 C} c := by
  have low : ∀ k, 2 ≤ k → Valid k c := by
    intro k hk n Ω _ μ A _ hA h
    refine union_lower_le hA fun i j hij => le_of_eq ?_
    simp only [measureReal_def, (h.pairwise hk hA hij).measure_inter_eq_mul, ENNReal.toReal_mul]
  have up : ∀ k, k ≤ 3 → ∀ C, Valid k C → C ≤ c := by
    intro k hk C hC
    by_contra h
    push Not at h
    obtain ⟨n, Ω, i, μ, A, hμ, hA, h3, hlt⟩ := sharp h
    exact absurd (hC n Ω i μ A hμ hA fun s hs => h3 s (hs.trans hk)) (not_le.2 hlt)
  exact ⟨⟨low 2 le_rfl, up 2 (by norm_num)⟩, ⟨low 3 (by norm_num), up 3 le_rfl⟩⟩

/-! ## The expected maximum of nonnegative variables -/

section maximum
variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [Nonempty ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}

/-- The maximum of finitely many variables. -/
def maxOf (X : ι → Ω → ℝ) (ω : Ω) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => X i ω

omit [MeasurableSpace Ω] in
lemma lt_maxOf (X : ι → Ω → ℝ) (t : ℝ) : {ω | t < maxOf X ω} = ⋃ i, {ω | t < X i ω} := by
  ext ω; simp [maxOf, Finset.lt_sup'_iff]

omit [IsProbabilityMeasure μ] in
lemma integrable_maxOf (hX : ∀ i, Integrable (X i) μ) : Integrable (maxOf X) μ := by
  have : maxOf X = Finset.univ.sup' Finset.univ_nonempty X := by
    ext ω; simp [maxOf, Finset.sup'_apply]
  rw [this]
  exact Finset.sup'_induction _ _ (p := fun f => Integrable f μ) (fun f hf g hg => hf.sup hg)
    fun i _ => hX i

omit [MeasurableSpace Ω] in
lemma maxOf_nonneg {ω : Ω} (h : ∀ i, 0 ≤ X i ω) : 0 ≤ maxOf X ω := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (h i).trans (Finset.le_sup' (fun i => X i ω) (Finset.mem_univ i))

omit [Nonempty ι] in
/-- The probability of a union of independent events, in the form that is needed here. -/
lemma union_of_iIndepFun (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y ν) (t : ℝ) :
    ν.real (⋃ i, {ω | t < Y i ω}) = 1 - ∏ i, (1 - ν.real {ω | t < Y i ω}) := by
  have hm : ∀ i, MeasurableSet {ω | t < Y i ω} := fun i => measurableSet_lt measurable_const (hY i)
  have h := hind.meas_iInter (s := fun i => {ω | t < Y i ω}ᶜ)
    fun i => ⟨{x | t < x}ᶜ, (measurableSet_lt measurable_const measurable_id).compl, rfl⟩
  have h2 : ν.real (⋃ i, {ω | t < Y i ω})ᶜ = ∏ i, (1 - ν.real {ω | t < Y i ω}) := by
    rw [Set.compl_iUnion, measureReal_def, h, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => probReal_compl_eq_one_sub (hm i)
  rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hm)] at h2
  linarith

/-- **The expected maximum.** Let the `X i` be nonnegative and integrable, with
`P(X i > t, X j > t) ≤ P(X i > t) P(X j > t)` for `i ≠ j` and `t > 0`; pairwise independent
variables have this property. Let the `Y i` be independent, with the same laws. Then the
expected maximum of the `X i` is at least `c` times the expected maximum of the `Y i`. -/
theorem max_lower (hX : ∀ i, Measurable (X i)) (hX0 : ∀ i ω, 0 ≤ X i ω)
    (hXi : ∀ i, Integrable (X i) μ) (hlaw : ∀ i, IdentDistrib (X i) (Y i) μ ν)
    (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y ν)
    (hneg : ∀ i j, i ≠ j → ∀ t, 0 < t → μ.real ({ω | t < X i ω} ∩ {ω | t < X j ω})
      ≤ μ.real {ω | t < X i ω} * μ.real {ω | t < X j ω}) :
    c * ∫ ω, maxOf Y ω ∂ν ≤ ∫ ω, maxOf X ω ∂μ := by
  have hY0 : 0 ≤ᵐ[ν] maxOf Y := by
    have : ∀ᵐ ω ∂ν, ∀ i, 0 ≤ Y i ω := ae_all_iff.2 fun i =>
      (hlaw i).ae_snd (p := fun x => 0 ≤ x) (measurableSet_le measurable_const measurable_id)
        (Filter.Eventually.of_forall (hX0 i))
    filter_upwards [this] with ω h using maxOf_nonneg h
  have hX0' : 0 ≤ᵐ[μ] maxOf X := Filter.Eventually.of_forall fun ω => maxOf_nonneg fun i => hX0 i ω
  have hiX := integrable_maxOf hXi
  have hiY := integrable_maxOf fun i => (hlaw i).integrable_snd (hXi i)
  rw [hiY.integral_eq_integral_meas_lt hY0, hiX.integral_eq_integral_meas_lt hX0',
    ← integral_const_mul]
  have hc := c_bounds.1
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity) ?_ ?_
  · refine integrable_toReal_of_lintegral_ne_top ?_ ?_
    · have : Antitone fun t : ℝ => μ {ω | t < maxOf X ω} := fun s t hst =>
        measure_mono fun ω h => lt_of_le_of_lt hst h
      exact this.measurable.aemeasurable
    · rw [← lintegral_eq_lintegral_meas_lt μ hX0' hiX.aemeasurable]
      exact hiX.lintegral_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have e : ∀ i, ν.real {ω | t < Y i ω} = μ.real {ω | t < X i ω} := fun i => by
      rw [measureReal_def, measureReal_def]
      exact congrArg _ ((hlaw i).measure_mem_eq (measurableSet_lt measurable_const
        measurable_id)).symm
    simp only [lt_maxOf]
    rw [union_of_iIndepFun hY hind, Finset.prod_congr rfl fun i _ => by rw [e i]]
    exact union_lower_le (fun i => measurableSet_lt measurable_const (hX i))
      fun i j hij => hneg i j hij t ht

end maximum

end PairwiseUnion

#print axioms PairwiseUnion.union_lower
#print axioms PairwiseUnion.union_lower_indep
#print axioms PairwiseUnion.triple_law
#print axioms PairwiseUnion.triple_ratio_tendsto
#print axioms PairwiseUnion.three_wise_law
#print axioms PairwiseUnion.three_wise_ratio_tendsto
#print axioms PairwiseUnion.sharp
#print axioms PairwiseUnion.c_isGreatest
#print axioms PairwiseUnion.max_lower
