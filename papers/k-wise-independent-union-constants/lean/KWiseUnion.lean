import Mathlib

/-!
# The union of 4-wise independent events: the sharp constant

Let `A i` be finitely many events with probabilities `p i`, such that any four of them are
independent. For independent events the union has probability `1 - ∏ (1 - p i)`.

* `c = 4/(5(1 - exp (-2))) = 0.92521...` is the constant.
* `none_lt`: for every `k`, the reduction to one variable, as an upper bound for the probability
  that no event happens. This is Theorem 1(a) of the paper together with weak duality.
* `union_lower`: the union has more than `c * (1 - ∏ (1 - p i))`, if some `p i` is not 0.
* `five_wise_law`: an explicit example of 5-wise independent events, for every `n ≥ 6`.
* `c_isGreatest`: `c` is the largest constant, for 4-wise and for 5-wise independent events.

The idea of `none_lt`. In the paper, an event `A i` that happens is replaced by a Poisson variable
`N i` that is conditioned to be positive. Here no new random variables are needed. The power series
`exp (s X)` stands for the mean of `(1 + X)^N`, and a test function `q` is a linear form on power
series: `X^j` is sent to the `j`-th forward difference of `q` at 0. Conditioning replaces
`exp (s X)` by `1 + (exp (s X) - 1)/p`. A product of more than `k` factors without constant term
is sent to 0. So only the probabilities of at most `k` events at a time are needed.
-/
open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace KWiseUnion

/-! ## 1. Test functions -/

/-- The function `q(z) = ∑_{j ≤ k} a j * C(z, j)` on the natural numbers. Every polynomial of degree
at most `k` has this form. -/
def val (k : ℕ) (a : ℕ → ℝ) (z : ℕ) : ℝ := ∑ j ∈ range (k + 1), a j * (z.choose j : ℝ)

/-- The mean of `q(Z)` for a Poisson variable `Z` with mean `T`: the factorial moments are `T^j`. -/
def mean (k : ℕ) (a : ℕ → ℝ) (T : ℝ) : ℝ := ∑ j ∈ range (k + 1), a j * (T ^ j / j.factorial)

/-- `X^j ↦ a j` for `j ≤ k`, and `X^j ↦ 0` for `j > k`. -/
def pair (k : ℕ) (a : ℕ → ℝ) : PowerSeries ℝ →ₗ[ℝ] ℝ :=
  ∑ j ∈ range (k + 1), a j • PowerSeries.coeff j

lemma pair_apply (k : ℕ) (a : ℕ → ℝ) (f : PowerSeries ℝ) :
    pair k a f = ∑ j ∈ range (k + 1), a j * PowerSeries.coeff j f := by
  simp [pair, LinearMap.sum_apply]

/-- `1 + X`, the shift by one. -/
def sh : PowerSeries ℝ := 1 + PowerSeries.X

/-- The series `exp (s X)`. -/
def ex (s : ℝ) : PowerSeries ℝ := PowerSeries.rescale s (PowerSeries.exp ℝ)

lemma coeff_sh (r j : ℕ) : PowerSeries.coeff j (sh ^ r) = (r.choose j : ℝ) := by
  have : sh = ((1 + Polynomial.X : Polynomial ℝ) : PowerSeries ℝ) := by simp [sh]
  rw [this, ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

lemma coeff_ex (s : ℝ) (j : ℕ) : PowerSeries.coeff j (ex s) = s ^ j / j.factorial := by
  simp [ex, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

lemma ex_add (s t : ℝ) : ex s * ex t = ex (s + t) := PowerSeries.exp_mul_exp_eq_exp_add s t

lemma ex_zero : ex 0 = 1 := by
  ext j
  rw [coeff_ex, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos j with h | h
  · simp [h]
  · simp [h.ne']

lemma ex_sum {ι : Type*} (s : ι → ℝ) (V : Finset ι) : ∏ i ∈ V, ex (s i) = ex (∑ i ∈ V, s i) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a V ha ih => rw [prod_insert ha, sum_insert ha, ih, ex_add]

lemma pair_sh (k : ℕ) (a : ℕ → ℝ) (r : ℕ) : pair k a (sh ^ r) = val k a r := by
  simp [pair_apply, val, coeff_sh]

lemma pair_ex (k : ℕ) (a : ℕ → ℝ) (T : ℝ) : pair k a (ex T) = mean k a T := by
  simp [pair_apply, mean, coeff_ex]

lemma choose_div (s : ℝ) (j r : ℕ) : s ^ (r + j) / (r + j).factorial * ((r + j).choose j : ℝ)
    = s ^ r / r.factorial * (s ^ j / j.factorial) := by
  have e : ((r + j).choose j : ℝ) * j.factorial * r.factorial = (r + j).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j r)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have h1 : ((r + j).choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left j r)).ne'
  rw [← e, pow_add]
  field_simp

/-- The factorial moments of the Poisson law. -/
lemma hasSum_choose (s : ℝ) (j : ℕ) :
    HasSum (fun r : ℕ => s ^ r / r.factorial * (r.choose j : ℝ))
      (exp s * (s ^ j / j.factorial)) := by
  have h : HasSum (fun r : ℕ => s ^ r / r.factorial) (exp s) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp s
  have h1 := h.mul_right (s ^ j / j.factorial)
  simp only [← choose_div] at h1
  have h0 : ∑ i ∈ range j, s ^ i / i.factorial * (i.choose j : ℝ) = 0 :=
    sum_eq_zero fun i hi => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hi)]; simp
  have h3 := (hasSum_nat_add_iff (f := fun r : ℕ => s ^ r / r.factorial * (r.choose j : ℝ)) j).1 h1
  rw [h0, add_zero] at h3
  exact h3

/-- `exp (s X)` is the mean of `(1 + X)^N` for a Poisson variable `N` with mean `s`. -/
lemma hasSum_pair (k : ℕ) (a : ℕ → ℝ) (s : ℝ) (f : PowerSeries ℝ) :
    HasSum (fun r : ℕ => s ^ r / r.factorial * pair k a (f * sh ^ r))
      (exp s * pair k a (f * ex s)) := by
  have h : ∀ g, pair k a (f * g) = ∑ j ∈ range (k + 1), ∑ x ∈ antidiagonal j,
      a j * (PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g) := by
    intro g; simp [pair_apply, PowerSeries.coeff_mul, mul_sum]
  simp only [h, mul_sum]
  refine hasSum_sum fun j _ => hasSum_sum fun x _ => ?_
  have := (hasSum_choose s x.2).mul_left (a j * PowerSeries.coeff x.1 f)
  simp only [coeff_ex, coeff_sh]
  have e : ∀ u v w : ℝ, u * (a j * (PowerSeries.coeff x.1 f * v)) =
      a j * PowerSeries.coeff x.1 f * (u * v) := fun u v _ => by ring
  simp only [e _ _ 0]
  exact this

/-! ## 2. One event -/

/-- For an event of probability `p = 1 - exp (-s)`: `(1 + X)^N` for a Poisson variable `N` with mean
`s`, averaged under the condition `N > 0`, and minus 1. It is 0 if `p = 0`. -/
def dif (p : ℝ) : PowerSeries ℝ := p⁻¹ • (ex (-log (1 - p)) - 1)

lemma smul_dif {p : ℝ} : p • dif p = ex (-log (1 - p)) - 1 := by
  unfold dif
  by_cases h : p = 0
  · simp [h, ex_zero]
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

lemma X_dvd_dif (p : ℝ) : PowerSeries.X ∣ dif p := by
  rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, dif, map_smul,
    map_sub, coeff_ex]
  simp

/-- All values of the shifted functional are nonnegative, and positive far out. -/
def Good (k : ℕ) (a : ℕ → ℝ) (f : PowerSeries ℝ) : Prop :=
  (∀ m, 0 ≤ pair k a (f * sh ^ m)) ∧ ∃ M, ∀ m, M ≤ m → 0 < pair k a (f * sh ^ m)

lemma Good.pos {k : ℕ} {a : ℕ → ℝ} {f : PowerSeries ℝ} (h : Good k a f) {p : ℝ} (h0 : 0 < p)
    (h1 : p < 1) (m : ℕ) : 0 < pair k a (f * (1 + dif p) * sh ^ m) := by
  obtain ⟨hn, M, hM⟩ := h
  set s := -log (1 - p) with hs
  have hs0 : 0 < s := by
    have := log_neg (show 0 < 1 - p by linarith) (by linarith)
    linarith
  have hp : exp (-s) = 1 - p := by rw [hs, neg_neg, exp_log (by linarith)]
  have hS := hasSum_pair k a s (f * sh ^ m)
  have hterm : ∀ r : ℕ, 0 ≤ s ^ r / r.factorial * pair k a (f * sh ^ m * sh ^ r) := fun r => by
    rw [mul_assoc f, ← pow_add]; exact mul_nonneg (by positivity) (hn _)
  have hbig : 0 < s ^ (M + 1) / (M + 1).factorial * pair k a (f * sh ^ m * sh ^ (M + 1)) := by
    rw [mul_assoc f, ← pow_add]; exact mul_pos (by positivity) (hM _ (by omega))
  have hle := sum_le_hasSum {0, M + 1} (fun r _ => hterm r) hS
  rw [sum_pair (by omega)] at hle
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_one] at hle
  have key : pair k a (f * sh ^ m) < exp s * pair k a (f * sh ^ m * ex s) := by linarith
  have e : p * pair k a (f * (1 + dif p) * sh ^ m)
      = pair k a (f * sh ^ m * ex s) - exp (-s) * pair k a (f * sh ^ m) := by
    rw [← smul_eq_mul p, ← map_smul, ← smul_eq_mul (exp (-s)), ← map_smul, ← map_sub, hp]
    congr 1
    have : p • (f * (1 + dif p) * sh ^ m) = p • (f * sh ^ m) + f * sh ^ m * (p • dif p) := by
      rw [mul_smul_comm, ← smul_add]; congr 1; ring
    rw [this, smul_dif, sub_smul, one_smul]; ring
  have h2 : exp (-s) * pair k a (f * sh ^ m) < pair k a (f * sh ^ m * ex s) := by
    have := mul_lt_mul_of_pos_left key (exp_pos (-s))
    rwa [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at this
  by_contra hc
  push Not at hc
  nlinarith

lemma Good.mul {k : ℕ} {a : ℕ → ℝ} {f : PowerSeries ℝ} (h : Good k a f) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p < 1) : Good k a (f * (1 + dif p)) := by
  rcases h0.eq_or_lt with h0 | h0
  · have : dif p = 0 := by simp [dif, ← h0]
    simpa [this] using h
  · exact ⟨fun m => (h.pos h0 h1 m).le, 0, fun m _ => h.pos h0 h1 m⟩

lemma good_prod {ι : Type*} {k : ℕ} {a : ℕ → ℝ} (hq : ∀ z, 0 ≤ val k a z)
    (hq' : ∃ M, ∀ z, M ≤ z → 0 < val k a z) {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1)
    (V : Finset ι) : Good k a (∏ i ∈ V, (1 + dif (p i))) := by
  classical
  induction V using Finset.induction_on with
  | empty => simpa [Good, pair_sh] using ⟨hq, hq'⟩
  | insert i V hi ih => rw [prod_insert hi, mul_comm]; exact ih.mul (h0 i) (h1 i)

/-! ## 3. From the events to one variable -/

/-- `k`-wise independence of events: the product formula for all families of at most `k` events. -/
def KWiseIndep {Ω ι : Type*} [MeasurableSpace Ω] (k : ℕ) (A : ι → Set Ω) (μ : Measure Ω) : Prop :=
  ∀ s : Finset ι, s.card ≤ k → μ.real (⋂ i ∈ s, A i) = ∏ i ∈ s, μ.real (A i)

section reduction
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : ι → Set Ω}

/-- The exponent `T` with `∏ (1 - p i) = exp (-T)`. -/
def total (p : ι → ℝ) : ℝ := ∑ i, -log (1 - p i)

omit [Fintype ι] in
lemma pair_large {k : ℕ} {a : ℕ → ℝ} (p : ι → ℝ) {V : Finset ι} (hV : k < V.card) :
    pair k a (∏ i ∈ V, dif (p i)) = 0 := by
  have h : PowerSeries.X ^ V.card ∣ ∏ i ∈ V, dif (p i) := by
    rw [← prod_const]; exact prod_dvd_prod_of_dvd _ _ fun i _ => X_dvd_dif (p i)
  rw [PowerSeries.X_pow_dvd_iff] at h
  rw [pair_apply]
  exact sum_eq_zero fun j hj => by rw [h j (by have := mem_range.1 hj; omega), mul_zero]

/-- **The reduction to one variable, upper bound, for every `k`.** Let `q(z) = ∑ a j * C(z, j)`,
`j ≤ k`, be nonnegative on the natural numbers, positive for large `z`, with `q(0) = 1`. Then the
probability that none of the `k`-wise independent events happens is smaller than the mean of `q`
under the Poisson law with mean `T = -∑ log (1 - p i)`. -/
theorem none_lt {k : ℕ} {a : ℕ → ℝ} (ha : a 0 = 1) (hq : ∀ z, 0 ≤ val k a z)
    (hq' : ∃ M, ∀ z, M ≤ z → 0 < val k a z) (hA : ∀ i, MeasurableSet (A i))
    (hind : KWiseIndep k A μ) (h1 : ∀ i, μ.real (A i) < 1) (hpos : ∃ i, μ.real (A i) ≠ 0) :
    1 - μ.real (⋃ i, A i) < mean k a (total fun i => μ.real (A i)) := by
  classical
  set p : ι → ℝ := fun i => μ.real (A i) with hp
  have h0 : ∀ i, 0 ≤ p i := fun i => measureReal_nonneg
  obtain ⟨i₀, hi₀⟩ := hpos
  have hi : 0 < p i₀ := lt_of_le_of_ne (h0 i₀) (Ne.symm hi₀)
  let U : Ω → Finset ι := fun ω => univ.filter fun i => ω ∈ A i
  let R : Finset ι → ℝ := fun V => pair k a (∏ i ∈ V, (1 + dif (p i)))
  have R0 : ∀ V, 0 ≤ R V := fun V => by
    simpa using (good_prod (k := k) (a := a) hq hq' h0 h1 V).1 0
  have R1 : ∀ V, i₀ ∈ V → 0 < R V := fun V hV => by
    have := (good_prod (k := k) (a := a) hq hq' h0 h1 (V.erase i₀)).pos hi (h1 i₀) 0
    rwa [pow_zero, mul_one, prod_erase_mul _ _ hV] at this
  have Re : R ∅ = 1 := by
    have := pair_sh k a 0
    simp only [pow_zero] at this
    simp only [R, prod_empty, this, val, sum_range_succ']
    simp [ha]
  -- the smallest value on the sets with the event `i₀`
  obtain ⟨e, he, hRe⟩ : ∃ e, 0 < e ∧ ∀ V, i₀ ∈ V → e ≤ R V := by
    have hne : (univ.filter fun V : Finset ι => i₀ ∈ V).Nonempty := ⟨{i₀}, by simp⟩
    obtain ⟨V, hV, hmin⟩ := exists_min_image _ R hne
    exact ⟨R V, R1 V (by simpa using hV), fun W hW => hmin W (by simpa using hW)⟩
  -- the expansion
  have expand : ∀ ω, R (U ω) = ∑ V : Finset ι, pair k a (∏ i ∈ V, dif (p i)) *
      (⋂ i ∈ V, A i).indicator 1 ω := by
    intro ω
    simp only [R, prod_one_add, map_sum]
    have : ∀ V : Finset ι, pair k a (∏ i ∈ V, dif (p i)) * (⋂ i ∈ V, A i).indicator 1 ω
        = if V ∈ (U ω).powerset then pair k a (∏ i ∈ V, dif (p i)) else 0 := by
      intro V
      have hiff : V ∈ (U ω).powerset ↔ ω ∈ ⋂ i ∈ V, A i := by
        simp [U, Finset.subset_iff]
      by_cases h : ω ∈ ⋂ i ∈ V, A i
      · rw [if_pos (hiff.2 h), Set.indicator_of_mem h]; simp
      · rw [if_neg (mt hiff.1 h), Set.indicator_of_notMem h]; simp
    simp only [this]
    rw [sum_ite_mem, univ_inter]
  have hmeas : ∀ V : Finset ι, MeasurableSet (⋂ i ∈ V, A i) := fun V =>
    V.measurableSet_biInter fun i _ => hA i
  have hint : ∀ V : Finset ι, Integrable (fun ω => pair k a (∏ i ∈ V, dif (p i)) *
      (⋂ i ∈ V, A i).indicator (1 : Ω → ℝ) ω) μ := fun V =>
    ((integrable_const (1:ℝ)).indicator (hmeas V)).const_mul _
  have hR : ∫ ω, R (U ω) ∂μ = mean k a (total p) := by
    simp only [expand]
    rw [integral_finsetSum _ fun V _ => hint V]
    have : ∀ V : Finset ι, ∫ ω, pair k a (∏ i ∈ V, dif (p i)) *
        (⋂ i ∈ V, A i).indicator (1 : Ω → ℝ) ω ∂μ = pair k a (∏ i ∈ V, p i • dif (p i)) := by
      intro V
      rw [integral_const_mul, integral_indicator_one (hmeas V), prod_smul, map_smul, smul_eq_mul,
        mul_comm]
      by_cases hV : V.card ≤ k
      · rw [hind V hV]
      · rw [pair_large p (not_le.1 hV), mul_zero, mul_zero]
    simp only [this]
    rw [← map_sum, ← powerset_univ, ← prod_one_add]
    simp only [smul_dif, add_sub_cancel]
    rw [ex_sum, pair_ex]; rfl
  have hRi : Integrable (fun ω => R (U ω)) μ := by
    simp only [expand]; exact integrable_finsetSum _ fun V _ => hint V
  have hU : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  have I1 : Integrable ((⋃ i, A i)ᶜ.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hU.compl
  have I2 : Integrable (fun ω => e * (A i₀).indicator (1 : Ω → ℝ) ω) μ :=
    ((integrable_const (1:ℝ)).indicator (hA i₀)).const_mul e
  have low : ∫ ω, ((⋃ i, A i)ᶜ.indicator (1 : Ω → ℝ) ω + e * (A i₀).indicator (1 : Ω → ℝ) ω) ∂μ
      ≤ ∫ ω, R (U ω) ∂μ := by
    refine integral_mono (I1.add I2) hRi fun ω => ?_
    by_cases hω : ω ∈ ⋃ i, A i
    · have hc : ω ∉ (⋃ i, A i)ᶜ := fun h => h hω
      by_cases hω' : ω ∈ A i₀
      · have := hRe (U ω) (by simpa [U] using hω')
        simpa only [Set.indicator_of_notMem hc, Set.indicator_of_mem hω', Pi.one_apply, mul_one,
          zero_add] using this
      · have := R0 (U ω)
        simpa only [Set.indicator_of_notMem hc, Set.indicator_of_notMem hω', mul_zero,
          zero_add] using this
    · have hω' : ω ∉ A i₀ := fun h => hω (Set.mem_iUnion.2 ⟨i₀, h⟩)
      have hU0 : U ω = ∅ := by
        ext i; simpa [U] using fun h => hω (Set.mem_iUnion.2 ⟨i, h⟩)
      simp only [hU0, Re, Set.indicator_of_mem (show ω ∈ (⋃ i, A i)ᶜ from hω),
        Set.indicator_of_notMem hω']
      simp
  rw [hR, integral_add I1 I2, integral_const_mul, integral_indicator_one hU.compl,
    integral_indicator_one (hA i₀), probReal_compl_eq_one_sub hU] at low
  have := mul_pos he hi
  simp only [hp] at this
  linarith

/-- The probability that no event happens, for independent events. -/
lemma exp_total {p : ι → ℝ} (h1 : ∀ i, p i < 1) : exp (-total p) = ∏ i, (1 - p i) := by
  rw [total, ← sum_neg_distrib, exp_sum]
  exact prod_congr rfl fun i _ => by rw [neg_neg, exp_log (by linarith [h1 i])]

lemma total_pos {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1) (h : ∃ i, p i ≠ 0) :
    0 < total p := by
  obtain ⟨i, hi⟩ := h
  have hi : 0 < p i := lt_of_le_of_ne (h0 i) (Ne.symm hi)
  refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
  · linarith [log_nonpos (show 0 ≤ 1 - p j by linarith [h1 j]) (by linarith [h0 j])]
  · linarith [log_neg (show 0 < 1 - p i by linarith [h1 i]) (by linarith)]

end reduction
/-! ## 4. Numbers -/

/-- The constant, `0.92521...` -/
def c : ℝ := 4 / (5 * (1 - exp (-2)))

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

lemma c_mul : c * exp (-2) = c - 4 / 5 := by
  have := exp_neg_two
  have h : (1 - exp (-2)) ≠ 0 := by linarith [this.2]
  unfold c; field_simp; ring

lemma c_bounds : 0.9252 < c ∧ c < 0.92522 := by
  obtain ⟨h1, h2⟩ := exp_neg_two
  unfold c
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

lemma exp_neg_three : 0.0497 < exp (-3) := by
  have h2 := exp_one_lt_d9
  have h : exp (-3) * (exp 1) ^ 3 = 1 := by
    rw [← exp_nat_mul, ← exp_add]; norm_num
  by_contra hc
  push Not at hc
  have := mul_le_mul hc (pow_le_pow_left₀ (exp_pos 1).le h2.le 3) (by positivity) (by norm_num)
  norm_num at this h
  linarith

/-- The Taylor polynomial of degree 3 lies below `exp`, on both sides of 0. -/
lemma cubic_le_exp (x : ℝ) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by
  let f : ℝ → ℝ := fun x => exp (-x) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6)
  have hf : ∀ x, HasDerivAt f (-(exp (-x) * x ^ 3 / 6)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2 + x ^ 3 / 6) (1 + x + x ^ 2 / 2) x := by
      have := (((hasDerivAt_id x).const_add 1).add ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 6)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      · norm_num; ring
      · simp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hd : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have h0 : f 0 = 1 := by simp [f]
  have key : f x ≤ 1 := by
    rw [← h0]
    rcases le_total 0 x with hx | hx
    · refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn
        hd.differentiableOn (fun y hy => ?_) Set.self_mem_Ici hx hx
      rw [interior_Ici, Set.mem_Ioi] at hy
      rw [(hf y).deriv]
      have := exp_pos (-y)
      have : 0 ≤ exp (-y) * y ^ 3 / 6 := by positivity
      linarith
    · refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hd.continuous.continuousOn
        hd.differentiableOn (fun y hy => ?_) hx Set.self_mem_Iic hx
      rw [interior_Iic, Set.mem_Iio] at hy
      rw [(hf y).deriv]
      have h1 := exp_pos (-y)
      have h2 : 0 ≤ (-y) ^ 3 := pow_nonneg (by linarith) 3
      nlinarith [mul_nonneg h1.le h2]
  have h1 := mul_le_mul_of_nonneg_left key (exp_pos x).le
  have h2 : exp x * f x = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp only [f]; rw [← mul_assoc, ← exp_add]; simp
  linarith

/-- The expansion of `exp (-S)` at the point `a`. -/
lemma expand_at (a u : ℝ) :
    exp (-a) * (1 - u + u ^ 2 / 2 - u ^ 3 / 6) ≤ exp (-(a + u)) := by
  have h := cubic_le_exp (-u)
  rw [neg_add, exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  linarith [show (-u) ^ 2 = u ^ 2 by ring, show (-u) ^ 3 = -u ^ 3 by ring]

/-! ## 5. The three test functions -/

lemma choose_three' (z : ℕ) : (z.choose 3 : ℝ) = z * (z - 1) * (z - 2) / 6 := by
  induction z with
  | zero => simp
  | succ z ih => rw [Nat.choose_succ_succ' z 2]; push_cast [Nat.cast_choose_two, ih]; ring

lemma choose_four' (z : ℕ) : (z.choose 4 : ℝ) = z * (z - 1) * (z - 2) * (z - 3) / 24 := by
  induction z with
  | zero => simp
  | succ z ih => rw [Nat.choose_succ_succ' z 3]; push_cast [choose_three', ih]; ring

lemma val_four (a : ℕ → ℝ) (z : ℕ) : val 4 a z = a 0 + a 1 * z + a 2 * (z * (z - 1) / 2)
    + a 3 * (z * (z - 1) * (z - 2) / 6) + a 4 * (z * (z - 1) * (z - 2) * (z - 3) / 24) := by
  simp [val, sum_range_succ, Nat.cast_choose_two, choose_three', choose_four']

lemma mean_four (a : ℕ → ℝ) (T : ℝ) :
    mean 4 a T = a 0 + a 1 * T + a 2 * T ^ 2 / 2 + a 3 * T ^ 3 / 6 + a 4 * T ^ 4 / 24 := by
  simp [mean, sum_range_succ, Nat.factorial]; ring

/-- `(1 - z)(1 - z/2)(1 - z/4)(1 - z/5)` -/
def a₁ : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then -1 else if j = 2 then 1 else
  if j = 3 then -9 / 10 else 3 / 5

/-- `(1 - z/2)(1 - z/3)(1 - z/5)(1 - z/6)` -/
def a₂ : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then -7 / 9 else if j = 2 then 5 / 9 else
  if j = 3 then -1 / 3 else 2 / 15

lemma val_a₁ (z : ℕ) : val 4 a₁ z = (z - 1) * (z - 2) * (z - 4) * (z - 5) / 40 := by
  rw [val_four]; simp [a₁]; ring

lemma val_a₂ (z : ℕ) : val 4 a₂ z = (z - 2) * (z - 3) * (z - 5) * (z - 6) / 180 := by
  rw [val_four]; simp [a₂]; ring

/-- The square of `1 - b z + d z (z - 1)/2` with `b = (1 + S)/σ`, `d = 1/σ`,
`σ = 1 + S + S^2/2`. -/
def a₃ (b d : ℝ) : ℕ → ℝ := fun j => if j = 0 then 1 else if j = 1 then (1 - b) ^ 2 - 1 else
  if j = 2 then (1 - 2 * b + d) ^ 2 - 2 * (1 - b) ^ 2 + 1 else
  if j = 3 then (1 - 3 * b + 3 * d) ^ 2 - 3 * (1 - 2 * b + d) ^ 2 + 3 * (1 - b) ^ 2 - 1 else
  (1 - 4 * b + 6 * d) ^ 2 - 4 * (1 - 3 * b + 3 * d) ^ 2 + 6 * (1 - 2 * b + d) ^ 2
    - 4 * (1 - b) ^ 2 + 1

lemma val_a₃ (b d : ℝ) (z : ℕ) :
    val 4 (a₃ b d) z = (1 - b * z + d * (z * (z - 1) / 2)) ^ 2 := by
  rw [val_four]; simp [a₃]; ring

lemma mean_a₃ {S : ℝ} (hS : 0 < S) :
    mean 4 (a₃ ((1 + S) / (1 + S + S ^ 2 / 2)) (1 / (1 + S + S ^ 2 / 2))) S
      = 1 / (1 + S + S ^ 2 / 2) := by
  have h : 1 + S + S ^ 2 / 2 ≠ 0 := by positivity
  rw [mean_four]; simp only [a₃]
  norm_num
  field_simp
  ring

/-- The one-variable inequality: for every `S > 0` one of the test functions is good enough. -/
lemma exists_test {S : ℝ} (hS : 0 < S) : ∃ a : ℕ → ℝ, a 0 = 1 ∧ (∀ z, 0 ≤ val 4 a z) ∧
    (∃ M, ∀ z, M ≤ z → 0 < val 4 a z) ∧ mean 4 a S ≤ 1 - c * (1 - exp (-S)) := by
  obtain ⟨c1, c2⟩ := c_bounds
  have split : ∀ (P : ℕ → Prop) (N : ℕ), (∀ z, z < N → P z) → (∀ t, P (N + t)) → ∀ z, P z := by
    intro P N h1 h2 z
    rcases lt_or_ge z N with h | h
    · exact h1 z h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h; exact h2 t
  have p1 : ∀ t : ℕ, 0 < val 4 a₁ (6 + t) := fun t => by
    rw [val_a₁]; push_cast
    have e : ((6:ℝ) + t - 1) * (6 + t - 2) * (6 + t - 4) * (6 + t - 5) / 40
      = (t + 5) * (t + 4) * (t + 2) * (t + 1) / 40 := by ring
    rw [e]; positivity
  have p2 : ∀ t : ℕ, 0 < val 4 a₂ (7 + t) := fun t => by
    rw [val_a₂]; push_cast
    have e : ((7:ℝ) + t - 2) * (7 + t - 3) * (7 + t - 5) * (7 + t - 6) / 180
      = (t + 5) * (t + 4) * (t + 2) * (t + 1) / 180 := by ring
    rw [e]; positivity
  have far : ∀ (a : ℕ → ℝ) (N : ℕ), (∀ t, 0 < val 4 a (N + t)) → ∃ M, ∀ z, M ≤ z → 0 < val 4 a z :=
    fun a N h => ⟨N, fun z hz => by obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hz; exact h t⟩
  rcases le_total S 2 with h2 | h2
  · refine ⟨a₁, by simp [a₁], split _ 6 (fun z hz => ?_) fun t => (p1 t).le, far _ 6 p1, ?_⟩
    · rw [val_a₁]; interval_cases z <;> norm_num
    rw [mean_four]; simp [a₁]
    rcases le_total S 1 with h1 | h1
    · have h := expand_at 0 S
      norm_num at h
      have h := mul_le_mul_of_nonneg_left h (show 0 ≤ c by linarith)
      have : 0 ≤ S * ((1 - 0.92522) * (1 - S / 2) + (3 / 20 - 0.92522 / 6) * S ^ 2
          - S ^ 3 / 40) := by
        apply mul_nonneg hS.le
        nlinarith [pow_le_one₀ hS.le h1 (n := 2), pow_le_one₀ hS.le h1 (n := 3)]
      nlinarith [mul_nonneg (sub_nonneg.2 c2.le)
        (show 0 ≤ S * (1 - S / 2 + S ^ 2 / 6) by nlinarith)]
    · obtain ⟨v, rfl⟩ : ∃ v, S = 2 + -v := ⟨2 - S, by ring⟩
      have h := mul_le_mul_of_nonneg_left (expand_at 2 (-v)) (show 0 ≤ c by linarith)
      rw [← mul_assoc, c_mul] at h
      have hv0 : 0 ≤ v := by linarith
      have hv1 : v ≤ 1 := by linarith
      have : 0 ≤ v * (0.1252 - (0.2 - 0.0626) * v + (0.05 + 0.1252 / 6) * v ^ 2 - v ^ 3 / 40) := by
        apply mul_nonneg hv0
        nlinarith [pow_le_one₀ hv0 hv1 (n := 3), mul_nonneg hv0 hv0]
      nlinarith [mul_nonneg (sub_nonneg.2 c1.le)
        (show 0 ≤ v * (1 + v / 2 + v ^ 2 / 6) by positivity)]
  rcases le_total S 2.7 with h27 | h27
  · refine ⟨a₂, by simp [a₂], split _ 7 (fun z hz => ?_) fun t => (p2 t).le, far _ 7 p2, ?_⟩
    · rw [val_a₂]; interval_cases z <;> norm_num
    rw [mean_four]; simp [a₂]
    obtain ⟨u, rfl⟩ : ∃ u, S = 2 + u := ⟨S - 2, by ring⟩
    have h := mul_le_mul_of_nonneg_left (expand_at 2 u) (show 0 ≤ c by linarith)
    rw [← mul_assoc, c_mul] at h
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 0.7 := by linarith
    have : 0 ≤ u * (7 / 45 - 0.12522 + (0.06261 - 7 / 90) * u + (1 / 90 - 0.02087) * u ^ 2
        - u ^ 3 / 180) := by
      apply mul_nonneg hu0
      nlinarith [pow_le_pow_left₀ hu0 hu1 2, pow_le_pow_left₀ hu0 hu1 3]
    nlinarith [mul_nonneg (sub_nonneg.2 c2.le) (show 0 ≤ u * (1 - u / 2 + u ^ 2 / 6) by nlinarith)]
  · set σ := 1 + S + S ^ 2 / 2 with hσ
    have hσ0 : 0 < σ := by positivity
    refine ⟨a₃ ((1 + S) / σ) (1 / σ), by simp [a₃], fun z => ?_, ?_, ?_⟩
    · rw [val_a₃]; positivity
    · obtain ⟨N, hN⟩ := exists_nat_gt (2 * (1 + S) + 1)
      refine ⟨N, fun z hz => ?_⟩
      have hz' : (N:ℝ) ≤ z := by exact_mod_cast hz
      rw [val_a₃]
      have : 0 < 1 - (1 + S) / σ * z + 1 / σ * (z * (z - 1) / 2) := by
        have e : 1 - (1 + S) / σ * z + 1 / σ * (z * (z - 1) / 2)
          = 1 + z * (z - 1 - 2 * (1 + S)) / (2 * σ) := by field_simp; ring
        rw [e]
        have : 0 ≤ (z:ℝ) * (z - 1 - 2 * (1 + S)) := mul_nonneg (by positivity) (by linarith)
        positivity
      positivity
    · rw [mean_a₃ hS, div_le_iff₀ hσ0]
      rcases le_total S 4.1 with h4 | h4
      · obtain ⟨u, rfl⟩ : ∃ u, S = 3 + u := ⟨S - 3, by ring⟩
        have h := expand_at 3 u
        have e3 := exp_neg_three
        have hu0 : -0.3 ≤ u := by linarith
        have hu1 : u ≤ 1.1 := by linarith
        have hp : 0 ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 := by nlinarith [sq_nonneg (u - 1), sq_nonneg u]
        have h1 : 0.9252 * (0.0497 * (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) ≤ c * exp (-(3 + u)) :=
          mul_le_mul c1.le ((mul_le_mul_of_nonneg_right e3.le hp).trans h) (by positivity)
            (by linarith)
        have h2 : 1 ≤ (1 - 0.92522 + 0.9252 * (0.0497 * (1 - u + u ^ 2 / 2 - u ^ 3 / 6)))
            * (1 + (3 + u) + (3 + u) ^ 2 / 2) := by
          rcases le_total 0 u with h0 | h0
          · nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0,
              mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hu1),
              mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) (sub_nonneg.2 hu1),
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) h0) (sub_nonneg.2 hu1)]
          · obtain ⟨w, rfl⟩ : ∃ w, u = -w := ⟨-u, by ring⟩
            have w0 : 0 ≤ w := by linarith
            have w1 : 0 ≤ 0.3 - w := by linarith
            nlinarith [mul_nonneg w0 w1, mul_nonneg w1 w1, mul_nonneg (mul_nonneg w0 w0) w1,
              mul_nonneg (mul_nonneg (mul_nonneg w0 w0) w0) w1, pow_nonneg w0 5]
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ hσ0.le)
        linarith
      · have h2 : 1 ≤ (1 - 0.92522) * σ := by rw [hσ]; nlinarith
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ hσ0.le)
        nlinarith [exp_pos (-S)]
/-! ## 6. The lower bound -/

/-- **The lower bound, strict.** If the events are 4-wise independent and one of them has positive
probability, then the union has more than `c` times the probability that it would have for
independent events. -/
theorem union_lower {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hind : KWiseIndep 4 A μ) (hpos : ∃ i, μ.real (A i) ≠ 0) :
    c * (1 - ∏ i, (1 - μ.real (A i))) < μ.real (⋃ i, A i) := by
  by_cases h1 : ∀ i, μ.real (A i) < 1
  · have hS := total_pos (fun i => measureReal_nonneg) h1 hpos
    obtain ⟨a, ha, hq, hq', hm⟩ := exists_test hS
    have h := none_lt ha hq hq' hA hind h1 hpos
    rw [exp_total h1] at hm
    linarith
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    have h2 : μ.real (A i) = 1 := le_antisymm measureReal_le_one hi
    have h3 : ∏ i, (1 - μ.real (A i)) = 0 := prod_eq_zero (mem_univ i) (by rw [h2, sub_self])
    have h4 : μ.real (A i) ≤ μ.real (⋃ i, A i) := measureReal_mono (Set.subset_iUnion A i)
    rw [h3, sub_zero, mul_one]
    linarith [c_bounds.2]

/-- The lower bound without a condition on the probabilities. -/
theorem union_lower_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hind : KWiseIndep 4 A μ) :
    c * (1 - ∏ i, (1 - μ.real (A i))) ≤ μ.real (⋃ i, A i) := by
  by_cases h : ∃ i, μ.real (A i) ≠ 0
  · exact (union_lower hA hind h).le
  · push Not at h
    simp [h]

/-! ## 7. The example: none, or one, two, four, five or all events -/

section law

/-- An outcome is the set of the events that happen. All sets of outcomes are measurable. -/
local instance (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤

/-- The event with the number `i`. -/
def ev (n : ℕ) (i : Fin n) : Set (Finset (Fin n)) := {u | i ∈ u}

/-- The probability measure that gives the weight `g j` to every set of `j` events. -/
def law (n : ℕ) (g : ℕ → ℝ) : Measure (Finset (Fin n)) :=
  ∑ u, ENNReal.ofReal (g u.card) • Measure.dirac u

variable {n : ℕ} {g : ℕ → ℝ}

lemma law_real (hg : ∀ j, 0 ≤ g j) (T : Finset (Fin n) → Prop) [DecidablePred T] :
    (law n g).real {u | T u} = ∑ u with T u, g u.card := by
  rw [measureReal_def, law, Measure.finsetSum_apply, ENNReal.toReal_sum ?_,
    Finset.sum_filter]
  swap
  · intro u _
    simp only [Measure.smul_apply, smul_eq_mul]
    finiteness
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : T u <;> simp [h, hg _]

/-- The probability that all events in `s` happen: a sum over the size `j`. -/
lemma law_inter (hg : ∀ j, 0 ≤ g j) (s : Finset (Fin n)) :
    (law n g).real (⋂ i ∈ s, ev n i)
      = ∑ j ∈ range (n + 1),
        if s.card ≤ j then ((n - s.card).choose (j - s.card) : ℝ) * g j else 0 := by
  have e : (⋂ i ∈ s, ev n i) = {u | s ⊆ u} := by
    ext u; simp [ev, Finset.subset_iff]
  rw [e, law_real hg]
  have hm : ∀ u ∈ (univ.filter fun u : Finset (Fin n) => s ⊆ u), u.card ∈ range (n + 1) := by
    intro u _
    have := card_le_univ u
    rw [Fintype.card_fin] at this
    exact mem_range.2 (by omega)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j _ => ?_
  have h1 : ∀ u ∈ ((univ.filter fun u : Finset (Fin n) => s ⊆ u).filter fun u => u.card = j),
      g u.card = g j := fun u hu => by rw [(mem_filter.1 hu).2]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
  have h2 : ((univ.filter fun u : Finset (Fin n) => s ⊆ u).filter fun u => u.card = j)
      = (powersetCard j univ).filter (s ⊆ ·) := by
    ext u; simp [and_comm]
  rw [h2]
  split_ifs with h
  · rw [card_filter_powersetCard_subset s univ j (subset_univ _) h, card_univ, Fintype.card_fin]
  · have : (powersetCard j univ).filter (s ⊆ ·) = ∅ := by
      ext u
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, notMem_empty, iff_false,
        not_and]
      intro hu hs
      exact h (hu ▸ card_le_card hs)
    rw [this]; simp

/-- The weight of a set of `j` events in the example with `n = m + 6` events. -/
def wt (m : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then (m + 2) * ((m + 4) ^ 3 - 4 * (m + 4) ^ 2 + 4 * (m + 4) + 4) / (5 * (m + 4) ^ 4) else
  if j = 1 then 2 * m * (m + 2) / (3 * (m + 4) ^ 4) else
  if j = 2 then 4 * (m + 2) * (m ^ 2 + 6 * m + 12) / (3 * (m + 4) ^ 5) else
  if j = 4 then 32 / (m + 4) ^ 5 else
  if j = 5 then 16 * m / ((m + 1) * (m + 4) ^ 5) else
  if j = m + 6 then 16 * (m + 2) / ((m + 1) * (m + 4) ^ 5) else 0

lemma wt_nonneg (m j : ℕ) : 0 ≤ wt m j := by
  have h : (0:ℝ) ≤ (m + 4) ^ 3 - 4 * (m + 4) ^ 2 + 4 * (m + 4) + 4 := by
    have : ((m:ℝ) + 4) ^ 3 - 4 * (m + 4) ^ 2 + 4 * (m + 4) + 4 = (m + 4) * (m + 2) ^ 2 + 4 := by
      ring
    rw [this]; positivity
  unfold wt
  split_ifs <;> positivity

lemma choose_five' (z : ℕ) :
    (z.choose 5 : ℝ) = z * (z - 1) * (z - 2) * (z - 3) * (z - 4) / 120 := by
  induction z with
  | zero => simp
  | succ z ih => rw [Nat.choose_succ_succ' z 4]; push_cast [choose_four', ih]; ring

/-- The number of events that happen has the same first five factorial moments as for independent
events. -/
lemma wt_moment (m i : ℕ) (hi : i ≤ 5) :
    ∑ j ∈ range (m + 6 + 1), (if i ≤ j then ((m + 6 - i).choose (j - i) : ℝ) * wt m j else 0)
      = (2 / (m + 4)) ^ i := by
  have hs : ({0, 1, 2, 4, 5, m + 6} : Finset ℕ) ⊆ range (m + 6 + 1) := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rw [mem_range]; omega
  rw [← sum_subset hs fun j _ hj => ?_]
  swap
  · simp only [mem_insert, mem_singleton, not_or] at hj
    obtain ⟨h0, h1, h2, h4, h5, h6⟩ := hj
    simp [wt, h0, h1, h2, h4, h5, h6]
  rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
    sum_insert (by simp), sum_singleton]
  have w0 : wt m 0 = (m + 2) * ((m + 4) ^ 3 - 4 * (m + 4) ^ 2 + 4 * (m + 4) + 4)
    / (5 * (m + 4) ^ 4) := by simp [wt]
  have w1 : wt m 1 = 2 * m * (m + 2) / (3 * (m + 4) ^ 4) := by simp [wt]
  have w2 : wt m 2 = 4 * (m + 2) * (m ^ 2 + 6 * m + 12) / (3 * (m + 4) ^ 5) := by simp [wt]
  have w4 : wt m 4 = 32 / (m + 4) ^ 5 := by simp [wt]
  have w5 : wt m 5 = 16 * m / ((m + 1) * (m + 4) ^ 5) := by simp [wt]
  have w6 : wt m (m + 6) = 16 * (m + 2) / ((m + 1) * (m + 4) ^ 5) := by simp [wt]
  rw [w0, w1, w2, w4, w5, w6, Nat.choose_self, if_pos (by omega : i ≤ m + 6)]
  have h1 : (m:ℝ) + 1 ≠ 0 := by positivity
  have h4 : (m:ℝ) + 4 ≠ 0 := by positivity
  interval_cases i
  all_goals
    norm_num [Nat.cast_choose_two, choose_three', choose_four', choose_five',
      show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
    field_simp
    ring

/-- **The example**, for `n = m + 6 ≥ 6` events. Each event has probability `2/(n-2)`, the events
are 5-wise independent, and the union has probability `1 - (n-4)((n-4)^2 (n-2) + 4)/(5 (n-2)^4)`. -/
theorem five_wise_law (m : ℕ) : ∃ μ : Measure (Finset (Fin (m + 6))), IsProbabilityMeasure μ ∧
    (∀ i, μ.real (ev (m + 6) i) = 2 / (m + 4)) ∧ KWiseIndep 5 (ev (m + 6)) μ ∧
    μ.real (⋃ i, ev (m + 6) i) = 1 - (m + 2) * ((m + 2) ^ 2 * (m + 4) + 4) / (5 * (m + 4) ^ 4) := by
  have hg := wt_nonneg m
  have h : ∀ s : Finset (Fin (m + 6)), s.card ≤ 5 →
      (law (m + 6) (wt m)).real (⋂ i ∈ s, ev (m + 6) i) = (2 / (m + 4)) ^ s.card := fun s hs => by
    rw [law_inter hg]; exact wt_moment m s.card hs
  have h1 : ∀ i, (law (m + 6) (wt m)).real (ev (m + 6) i) = 2 / (m + 4) := fun i => by
    have := h {i} (by simp)
    simpa using this
  have hp : IsProbabilityMeasure (law (m + 6) (wt m)) := by
    constructor
    have := h ∅ (by simp)
    simp only [notMem_empty, Set.iInter_of_empty, Set.iInter_univ, card_empty, pow_zero,
      measureReal_def] at this
    rwa [ENNReal.toReal_eq_one_iff] at this
  refine ⟨law (m + 6) (wt m), hp, h1, fun s hs => ?_, ?_⟩
  · rw [h s hs, prod_congr rfl fun i _ => h1 i, prod_const]
  · have e : (⋃ i, ev (m + 6) i)ᶜ = {u : Finset (Fin (m + 6)) | u = ∅} := by
      ext u; simp [ev, Finset.eq_empty_iff_forall_notMem]
    have h2 := probReal_compl_eq_one_sub (μ := law (m + 6) (wt m))
      (show MeasurableSet (⋃ i, ev (m + 6) i) from MeasurableSpace.measurableSet_top)
    rw [e, law_real hg, sum_filter, sum_ite_eq' univ ∅, if_pos (mem_univ _), card_empty] at h2
    have h3 : wt m 0 = (m + 2) * ((m + 2) ^ 2 * (m + 4) + 4) / (5 * (m + 4) ^ 4) := by
      simp only [wt, if_true]; ring
    linarith

end law

/-! ## 8. The constant is sharp -/

open Filter Topology

lemma tendsto_inv_shift : Tendsto (fun m : ℕ => ((m:ℝ) + 4)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma tendsto_none :
    Tendsto (fun m : ℕ => 1 - (1 - 2 / ((m:ℝ) + 4)) ^ (m + 6)) atTop (𝓝 (1 - exp (-2))) := by
  have h1 : Tendsto (fun m : ℕ => (1 + (-2) / ((m + 4 : ℕ):ℝ)) ^ (m + 4)) atTop (𝓝 (exp (-2))) :=
    (Real.tendsto_one_add_div_pow_exp (-2)).comp (tendsto_add_atTop_nat 4)
  have h2 : Tendsto (fun m : ℕ => (1 - 2 * ((m:ℝ) + 4)⁻¹) ^ 2) atTop (𝓝 ((1 - 2 * 0) ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_inv_shift.const_mul 2)).pow 2
  have h3 := tendsto_const_nhds (x := (1:ℝ)).sub (h1.mul h2)
  simp only [mul_zero, sub_zero, one_pow, mul_one] at h3
  refine h3.congr fun m => ?_
  rw [show m + 6 = (m + 4) + 2 by ring, pow_add _ (m + 4) 2]
  push_cast
  simp only [div_eq_mul_inv, neg_mul, ← sub_eq_add_neg]

/-- In the example the ratio of the two probabilities tends to `c`. -/
theorem five_wise_ratio_tendsto : Tendsto (fun m : ℕ =>
    (1 - ((m:ℝ) + 2) * ((m + 2) ^ 2 * (m + 4) + 4) / (5 * (m + 4) ^ 4)) /
    (1 - (1 - 2 / ((m:ℝ) + 4)) ^ (m + 6))) atTop (𝓝 c) := by
  have h1 : Tendsto (fun m : ℕ => 1 - 1 / 5 * ((1 - 2 * ((m:ℝ) + 4)⁻¹)
      * ((1 - 2 * ((m:ℝ) + 4)⁻¹) ^ 2 + 4 * (((m:ℝ) + 4)⁻¹) ^ 3)))
      atTop (𝓝 (1 - 1 / 5 * ((1 - 2 * 0) * ((1 - 2 * 0) ^ 2 + 4 * 0 ^ 3)))) := by
    have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub (tendsto_inv_shift.const_mul 2)
    exact tendsto_const_nhds.sub
      ((h.mul ((h.pow 2).add ((tendsto_inv_shift.pow 3).const_mul 4))).const_mul _)
  have h := h1.div tendsto_none (by linarith [exp_neg_two.2])
  have e : (1 - 1 / 5 * ((1 - 2 * 0) * ((1 - 2 * 0) ^ 2 + 4 * 0 ^ 3))) / (1 - exp (-2)) = c := by
    unfold c; rw [← div_div]; norm_num
  rw [e] at h
  refine h.congr fun m => ?_
  simp only [Pi.div_apply]
  congr 1
  field_simp; ring

/-- **No larger constant works, not even for 5-wise independent events.** -/
theorem sharp {C : ℝ} (hC : c < C) : ∃ (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω)
    (μ : Measure Ω) (A : Fin n → Set Ω), IsProbabilityMeasure μ ∧ (∀ i, MeasurableSet (A i)) ∧
    KWiseIndep 5 A μ ∧ μ.real (⋃ i, A i) < C * (1 - ∏ i, (1 - μ.real (A i))) := by
  obtain ⟨m, hm⟩ := (five_wise_ratio_tendsto.eventually_lt_const hC).exists
  obtain ⟨μ, hμ, h1, h5, hU⟩ := five_wise_law m
  refine ⟨m + 6, _, ⊤, μ, ev (m + 6), hμ, fun _ => MeasurableSpace.measurableSet_top, h5, ?_⟩
  have hpos : 0 < 1 - (1 - 2 / ((m:ℝ) + 4)) ^ (m + 6) := by
    have h0 : 0 ≤ 1 - 2 / ((m:ℝ) + 4) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have h1 : 1 - 2 / ((m:ℝ) + 4) < 1 := by
      have : 0 < 2 / ((m:ℝ) + 4) := by positivity
      linarith
    linarith [pow_lt_one₀ h0 h1 (show m + 6 ≠ 0 by omega)]
  rw [div_lt_iff₀ hpos] at hm
  rw [hU, Finset.prod_congr rfl fun i _ => by rw [h1 i], Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact hm

/-- `C` is a valid constant for `k`-wise independent events. -/
def Valid (k : ℕ) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A : Fin n → Set Ω),
    IsProbabilityMeasure μ → (∀ i, MeasurableSet (A i)) → KWiseIndep k A μ →
    C * (1 - ∏ i, (1 - μ.real (A i))) ≤ μ.real (⋃ i, A i)

/-- **Main theorem.** `c = 4/(5(1 - exp (-2)))` is the largest valid constant for 4-wise
independent events, and also for 5-wise independent events. -/
theorem c_isGreatest : IsGreatest {C | Valid 4 C} c ∧ IsGreatest {C | Valid 5 C} c := by
  have low : ∀ k, 4 ≤ k → Valid k c := by
    intro k hk n Ω _ μ A _ hA h
    exact union_lower_le hA fun s hs => h s (hs.trans hk)
  have up : ∀ k, k ≤ 5 → ∀ C, Valid k C → C ≤ c := by
    intro k hk C hC
    by_contra h
    push Not at h
    obtain ⟨n, Ω, i, μ, A, hμ, hA, h5, hlt⟩ := sharp h
    exact absurd (hC n Ω i μ A hμ hA fun s hs => h5 s (hs.trans hk)) (not_le.2 hlt)
  exact ⟨⟨low 4 le_rfl, up 4 (by norm_num)⟩, ⟨low 5 (by norm_num), up 5 le_rfl⟩⟩

end KWiseUnion

#print axioms KWiseUnion.none_lt
#print axioms KWiseUnion.union_lower
#print axioms KWiseUnion.five_wise_law
#print axioms KWiseUnion.five_wise_ratio_tendsto
#print axioms KWiseUnion.sharp
#print axioms KWiseUnion.c_isGreatest
