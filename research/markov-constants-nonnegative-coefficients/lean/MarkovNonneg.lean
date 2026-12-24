import Mathlib

/-!
# The best Markov constant for polynomials with nonnegative coefficients and the weight `x^α exp(-x^s)`

`bestC n α s` is the supremum of `‖P'‖² / ‖P‖²` over all polynomials `P` of exact degree `n` with nonnegative
coefficients, with `‖P‖² = ∫_0^∞ x^α exp(-x^s) P(x)² dx`. Main results:

* `isLUB_max`: for `s ≥ 1` the least upper bound of the quotients is the larger one of the values for `x` and `x^n`.
* `conjecture`: the conjecture of G. V. Milovanović and R. Ž. Đorđević (1986), with the unique root `αn`.
* `false_of_lt_one`: for every `0 < s < 1` the formula fails for some `α` and `n`.
* `best_all`: for every `s > 0` the best constant is the largest one of the values for `x, x², …, xⁿ`.
-/

open MeasureTheory Set Real Filter Topology

namespace MarkovNonneg

/-! ### The inequality for finite sums -/

/-- `D N u c = ∑_{m<N} (1/(u+m) - 1/(u+c+m))` -/
noncomputable def D (N : ℕ) (u c : ℝ) : ℝ := ∑ m ∈ Finset.range N, (1 / (u + m) - 1 / (u + c + m))
/-- `E N u c = ∑_{m<N} (1/(u+m)² - 1/(u+c+m)²)` -/
noncomputable def E (N : ℕ) (u c : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, (1 / (u + m) ^ 2 - 1 / (u + c + m) ^ 2)

lemma D_succ (N : ℕ) (u c : ℝ) : D (N + 1) u c = (1 / u - 1 / (u + c)) + D N (u + 1) c := by
  unfold D
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun m _ => ?_
    push_cast; congr 2 <;> ring

lemma E_succ (N : ℕ) (u c : ℝ) :
    E (N + 1) u c = (1 / u ^ 2 - 1 / (u + c) ^ 2) + E N (u + 1) c := by
  unfold E
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun m _ => ?_
    push_cast; congr 3 <;> ring

lemma step {u c : ℝ} (hu : 0 < u) (hc : 0 < c) (hc2 : c ≤ 2) :
    3 / (u + 1) + 1 / (u + 1 + c) ≤ 1 / u + 3 / (u + c) := by
  have h1 : 0 < u + 1 := by linarith
  have h2 : 0 < u + c := by linarith
  have h3 : 0 < u + 1 + c := by linarith
  rw [div_add_div _ _ h1.ne' h3.ne', div_add_div _ _ hu.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ c = 2 - t := ⟨2 - c, by linarith, by ring⟩
  have h4 : 0 ≤ 2 - t := by linarith
  nlinarith [mul_nonneg hu.le ht, mul_nonneg hu.le h4, mul_nonneg ht h4, mul_nonneg (mul_nonneg hu.le ht) h4,
    mul_nonneg (mul_nonneg hu.le hu.le) ht, mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) hu.le) ht,
    mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) ht) h4, sq_nonneg t, mul_nonneg (mul_nonneg hu.le hu.le) h4,
    mul_nonneg (mul_nonneg (mul_nonneg hu.le hu.le) hu.le) h4]

lemma D_lt (N : ℕ) : ∀ {u c : ℝ}, 0 < u → 0 < c → c ≤ 2 → 2 * D N (u + 1) c < 1 / u + 3 / (u + c) := by
  induction N with
  | zero => intro u c hu hc _; simp only [D, Finset.range_zero, Finset.sum_empty, mul_zero]; positivity
  | succ N ih =>
    intro u c hu hc hc2
    have h1 := ih (u := u + 1) (by linarith) hc hc2
    have h2 := step hu hc hc2
    rw [D_succ]
    have e1 : 3 / (u + 1) = 3 * (1 / (u + 1)) := by ring
    have e2 : 3 / (u + 1 + c) = 3 * (1 / (u + 1 + c)) := by ring
    linarith

/-- The key inequality. -/
lemma key (N : ℕ) : ∀ {u c : ℝ}, 0 < u → 0 < c → c ≤ 2 → D (N + 1) u c ^ 2 < 2 * E (N + 1) u c := by
  have hstep : ∀ (N : ℕ) {u c : ℝ}, 0 < u → 0 < c → c ≤ 2 → 
      D N (u + 1) c ^ 2 ≤ 2 * E N (u + 1) c → D (N + 1) u c ^ 2 < 2 * E (N + 1) u c := by
    intro N u c hu hc hc2 h
    have h1 := D_lt N hu hc hc2
    have h2 : 0 < 1 / u - 1 / (u + c) := sub_pos.2 (one_div_lt_one_div_of_lt hu (by linarith))
    rw [D_succ, E_succ]
    have e2 : 3 / (u + c) = 3 * (1 / (u + c)) := by ring
    have e3 : 1 / u ^ 2 = (1 / u) ^ 2 := by ring
    have e4 : 1 / (u + c) ^ 2 = (1 / (u + c)) ^ 2 := by rw [one_div_pow]
    rw [e3, e4]
    rw [e2] at h1
    nlinarith [mul_pos h2 (sub_pos.2 h1)]
  induction N with
  | zero => intro u c hu hc hc2; exact hstep 0 hu hc hc2 (by simp [D, E])
  | succ N ih => intro u c hu hc hc2; exact hstep (N + 1) hu hc hc2 (ih (by linarith) hc hc2).le

/-! ### No interior maximum -/

lemma le_max_ends {f f' f'' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Icc a c ⊆ U)
    (h1 : ∀ x ∈ U, HasDerivAt f (f' x) x) (h2 : ∀ x ∈ U, HasDerivAt f' (f'' x) x)
    (h3 : ∀ x ∈ U, f' x = 0 → 0 < f'' x) {x : ℝ} (hx : x ∈ Icc a c) : f x ≤ max (f a) (f c) := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hac)
    (fun z hz => (h1 z (hsub hz)).continuousAt.continuousWithinAt)
  refine (hmax hx).trans ?_
  rcases eq_or_lt_of_le hy.1 with rfl | hay
  · exact le_max_left _ _
  rcases eq_or_lt_of_le hy.2 with rfl | hyc
  · exact le_max_right _ _
  exfalso
  have hyU := hsub hy
  have hlm : IsLocalMax f y := hmax.isLocalMax (Icc_mem_nhds hay hyc)
  have h0 : f' y = 0 := hlm.hasDerivAt_eq_zero (h1 y hyU)
  have hev : deriv f =ᶠ[𝓝 y] f' := by
    filter_upwards [hU.mem_nhds hyU] with z hz using (h1 z hz).deriv
  have hdd : deriv (deriv f) y = f'' y := by rw [hev.deriv_eq]; exact (h2 y hyU).deriv
  have hmin : IsLocalMin f y := isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact h3 y hyU h0)
    (by rw [(h1 y hyU).deriv, h0]) (h1 y hyU).continuousAt
  have hconst : f =ᶠ[𝓝 y] fun _ => f y := by
    filter_upwards [hlm, hmin] with z hz1 hz2 using le_antisymm hz1 hz2
  have h5 : deriv f =ᶠ[𝓝 y] fun _ => 0 := by
    have := hconst.deriv; simpa using this
  have h6 : deriv (deriv f) y = 0 := by rw [h5.deriv_eq]; simp
  have := h3 y hyU h0
  rw [hdd] at h6; linarith

/-! ### log Gamma as a limit -/

open Real.BohrMollerup

lemma tendsto_seq {x : ℝ} (hx : 0 < x) : Tendsto (logGammaSeq x) atTop (𝓝 (log (Gamma x))) := by
  have := BohrMollerup.tendsto_logGammaSeq (f := log ∘ Gamma) convexOn_log_Gamma (fun {y} hy => by
    rw [Function.comp_apply, Gamma_add_one hy.ne', log_mul hy.ne' (Gamma_pos_of_pos hy).ne', add_comm,
      Function.comp_apply]) hx
  simpa using this

/-- For `0 < b ≤ 1` the function `2 log x + log Γ(bx+p) - log Γ(bx+p+2b)` has no interior maximum. -/
lemma gamma_le_max {b p a c x : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (ha : 0 < a) (hap : 0 < b * a + p)
    (hac : a ≤ c) (hx : x ∈ Icc a c) :
    2 * log x + log (Gamma (b * x + p)) - log (Gamma (b * x + p + 2 * b)) ≤
      max (2 * log a + log (Gamma (b * a + p)) - log (Gamma (b * a + p + 2 * b)))
        (2 * log c + log (Gamma (b * c + p)) - log (Gamma (b * c + p + 2 * b))) := by
  set F : ℕ → ℝ → ℝ := fun N x => 2 * log x + logGammaSeq (b * x + p) N - logGammaSeq (b * x + p + 2 * b) N
  have hpos : ∀ z, a ≤ z → 0 < b * z + p := fun z hz => by nlinarith
  have hlim : ∀ z, a ≤ z → Tendsto (fun N => F N z) atTop
      (𝓝 (2 * log z + log (Gamma (b * z + p)) - log (Gamma (b * z + p + 2 * b)))) := fun z hz =>
    ((tendsto_seq (hpos z hz)).const_add _).sub (tendsto_seq (by linarith [hpos z hz]))
  refine le_of_tendsto_of_tendsto' (hlim x hx.1) ((hlim a le_rfl).max (hlim c hac)) fun N => ?_
  let U : Set ℝ := {z | 0 < z ∧ 0 < b * z + p}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const ((continuous_const.mul continuous_id).add continuous_const))
  have hF : ∀ z, F N z = 2 * log z - 2 * b * log N + 
      ∑ m ∈ Finset.range (N + 1), (log (b * z + p + 2 * b + m) - log (b * z + p + m)) := by
    intro z; simp only [F, logGammaSeq, Finset.sum_sub_distrib]; ring
  refine le_max_ends (f := F N) (f' := fun z => 2 / z - b * D (N + 1) (b * z + p) (2 * b))
    (f'' := fun z => -(2 / z ^ 2) + b ^ 2 * E (N + 1) (b * z + p) (2 * b)) hac hU
    (fun z hz => ⟨ha.trans_le hz.1, hpos z hz.1⟩) ?_ ?_ ?_ hx
  · rintro z ⟨hz, hz'⟩
    have : F N = fun z => 2 * log z - 2 * b * log N + 
      ∑ m ∈ Finset.range (N + 1), (log (b * z + p + 2 * b + m) - log (b * z + p + m)) := funext hF
    rw [this]
    have hs : HasDerivAt (fun z => ∑ m ∈ Finset.range (N + 1),
        (log (b * z + p + 2 * b + m) - log (b * z + p + m)))
        (∑ m ∈ Finset.range (N + 1), (b / (b * z + p + 2 * b + m) - b / (b * z + p + m))) z := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      have l1 : HasDerivAt (fun z => b * z + p + 2 * b + (m : ℝ)) b z := by
        simpa using ((((hasDerivAt_id z).const_mul b).add_const p).add_const (2 * b)).add_const (m : ℝ)
      have l2 : HasDerivAt (fun z => b * z + p + (m : ℝ)) b z := by
        simpa using (((hasDerivAt_id z).const_mul b).add_const p).add_const (m : ℝ)
      exact (l1.log (by linarith : (0 : ℝ) < _).ne').sub (l2.log (by linarith : (0 : ℝ) < _).ne')
    refine ((((hasDerivAt_log hz.ne').const_mul 2).sub_const (2 * b * log N)).add hs).congr_deriv ?_
    unfold D
    rw [div_eq_mul_inv, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by ring
  · rintro z ⟨hz, hz'⟩
    have hs : HasDerivAt (fun z => D (N + 1) (b * z + p) (2 * b)) (-(b * E (N + 1) (b * z + p) (2 * b))) z := by
      unfold D E
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine HasDerivAt.fun_sum fun m _ => ?_
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      have l1 : HasDerivAt (fun z => b * z + p + 2 * b + (m : ℝ)) b z := by
        simpa using ((((hasDerivAt_id z).const_mul b).add_const p).add_const (2 * b)).add_const (m : ℝ)
      have l2 : HasDerivAt (fun z => b * z + p + (m : ℝ)) b z := by
        simpa using (((hasDerivAt_id z).const_mul b).add_const p).add_const (m : ℝ)
      have q1 := l1.inv (by linarith : (0 : ℝ) < _).ne'
      have q2 := l2.inv (by linarith : (0 : ℝ) < _).ne'
      have e : (fun z => 1 / (b * z + p + (m : ℝ)) - 1 / (b * z + p + 2 * b + (m : ℝ))) =
          (fun z => b * z + p + (m : ℝ))⁻¹ - (fun z => b * z + p + 2 * b + (m : ℝ))⁻¹ := by
        funext z; simp [one_div]
      rw [e]
      exact (q2.sub q1).congr_deriv (by ring)
    have hi : HasDerivAt (fun z : ℝ => 2 / z) (-(2 / z ^ 2)) z := by
      have e : (fun z : ℝ => 2 / z) = fun z => 2 * z⁻¹ := by funext z; ring
      rw [e]
      exact ((hasDerivAt_inv hz.ne').const_mul 2).congr_deriv (by ring)
    exact (hi.sub (hs.const_mul b)).congr_deriv (by ring)
  · rintro z ⟨hz, hz'⟩ h0
    have hk := key N hz' (by linarith : 0 < 2 * b) (by linarith)
    have e1 : 2 / z = b * D (N + 1) (b * z + p) (2 * b) := by linarith
    have e2 : 2 / z ^ 2 = (2 / z) ^ 2 / 2 := by ring
    rw [e2, e1]
    nlinarith [mul_pos hb hb]


/-! ### Definitions -/

open Polynomial

/-- The weight `x^α exp(-x^s)`. -/
noncomputable def weight (α s x : ℝ) : ℝ := x ^ α * exp (-x ^ s)

/-- The square of the norm: `∫_0^∞ x^α exp(-x^s) P(x)² dx`. -/
noncomputable def normSq (α s : ℝ) (P : ℝ[X]) : ℝ := ∫ x in Ioi (0 : ℝ), weight α s x * P.eval x ^ 2

/-- Polynomials of exact degree `n` with nonnegative coefficients. -/
def W (n : ℕ) : Set ℝ[X] := {P | P.degree = n ∧ ∀ k, 0 ≤ P.coeff k}

/-- All quotients `‖P'‖² / ‖P‖²` with `P` in `W n`. -/
def ratios (n : ℕ) (α s : ℝ) : Set ℝ := {r | ∃ P ∈ W n, r = normSq α s (derivative P) / normSq α s P}

/-- The best constant `C_n(α; s)`. -/
noncomputable def bestC (n : ℕ) (α s : ℝ) : ℝ := sSup (ratios n α s)

/-- `H_k(α; s) = (k²/4) Γ((α+k-1)/s) / Γ((α+k+1)/s)`. -/
noncomputable def H (k : ℕ) (α s : ℝ) : ℝ :=
  (k : ℝ) ^ 2 / 4 * (Gamma ((α + k - 1) / s) / Gamma ((α + k + 1) / s))

/-! ### Moments -/

/-- `∫_0^∞ x^i x^α exp(-x^s) dx` -/
noncomputable def mom (α s : ℝ) (i : ℕ) : ℝ := (1 / s) * Gamma ((α + i + 1) / s)

section
variable {α s : ℝ} (hα : -1 < α) (hs : 0 < s)
include hα hs

lemma mom_pos (i : ℕ) : 0 < mom α s i := by
  have : (0 : ℝ) ≤ i := i.cast_nonneg
  exact mul_pos (by positivity) (Gamma_pos_of_pos (div_pos (by linarith) hs))

omit hα hs in
lemma weight_pow {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) (i : ℕ) :
    weight α s x * x ^ i = x ^ (α + i) * exp (-x ^ s) := by
  rw [weight, rpow_add hx, rpow_natCast]; ring

lemma integrable_pow (i : ℕ) : IntegrableOn (fun x => weight α s x * x ^ i) (Ioi 0) := by
  have h : (0 : ℝ) ≤ i := i.cast_nonneg
  exact (integrableOn_rpow_mul_exp_neg_rpow (p := s) (s := α + i) (by linarith) hs).congr_fun
    (fun x hx => (weight_pow hx i).symm) measurableSet_Ioi

lemma integral_pow' (i : ℕ) : ∫ x in Ioi (0 : ℝ), weight α s x * x ^ i = mom α s i := by
  have h : (0 : ℝ) ≤ i := i.cast_nonneg
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => weight_pow hx i),
    integral_rpow_mul_exp_neg_rpow hs (by linarith), mom]

lemma normSq_eq {P : ℝ[X]} {N : ℕ} (hN : P.natDegree < N) :
    normSq α s P = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      P.coeff j * P.coeff k * mom α s (j + k) := by
  have e : ∀ x, weight α s x * P.eval x ^ 2 = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      P.coeff j * P.coeff k * (weight α s x * x ^ (j + k)) := by
    intro x
    rw [eval_eq_sum_range' hN, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  unfold normSq
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    (integrable_pow hα hs (j + k)).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => (integrable_pow hα hs (j + k)).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_pow' hα hs]

lemma normSq_pos {P : ℝ[X]} (hP : P ≠ 0) (h0 : ∀ k, 0 ≤ P.coeff k) : 0 < normSq α s P := by
  rw [normSq_eq hα hs (Nat.lt_succ_self _)]
  have hm := mom_pos hα hs
  have hn : ∀ j k, 0 ≤ P.coeff j * P.coeff k * mom α s (j + k) := fun j k =>
    mul_nonneg (mul_nonneg (h0 j) (h0 k)) (hm _).le
  have hl : 0 < P.coeff P.natDegree := lt_of_le_of_ne (h0 _) (by simpa using (leadingCoeff_ne_zero.2 hP).symm)
  refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun k _ => hn j k) ⟨P.natDegree, by simp, ?_⟩
  exact Finset.sum_pos' (fun k _ => hn _ k) ⟨P.natDegree, by simp, mul_pos (mul_pos hl hl) (hm _)⟩

/-- `H_k` as a quotient of moments. -/
lemma H_mul_mom (i : ℕ) : H (i + 2) α s * mom α s (i + 2) = ((i : ℝ) + 2) ^ 2 / 4 * mom α s i := by
  have h : (0 : ℝ) ≤ i := i.cast_nonneg
  have hG : Gamma ((α + (i + 2 : ℕ) + 1) / s) ≠ 0 :=
    (Gamma_pos_of_pos (div_pos (by push_cast; linarith) hs)).ne'
  unfold H mom
  rw [show (α + ((i + 2 : ℕ) : ℝ) - 1) / s = (α + i + 1) / s by push_cast; ring]
  push_cast at hG ⊢
  field_simp

lemma H_pos {k : ℕ} (hk : 2 ≤ k) : 0 < H k α s := by
  have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact mul_pos (by positivity) (div_pos (Gamma_pos_of_pos (div_pos (by linarith) hs))
    (Gamma_pos_of_pos (div_pos (by linarith) hs)))

/-- The upper bound with any constant above all `H_k`, `2 ≤ k ≤ 2n`. -/
lemma upper {n : ℕ} (hn : 1 ≤ n) {K : ℝ} (hK : ∀ k, 2 ≤ k → k ≤ 2 * n → H k α s ≤ K) {P : ℝ[X]}
    (hP : P.natDegree ≤ n) (h0 : ∀ k, 0 ≤ P.coeff k) :
    normSq α s (derivative P) ≤ K * normSq α s P := by
  have hm := mom_pos hα hs
  have hK0 : 0 ≤ K := (H_pos hα hs le_rfl).le.trans (hK 2 le_rfl (by omega))
  have hd : (derivative P).natDegree < n := lt_of_le_of_lt (natDegree_derivative_le P) (by omega)
  have hn' : ∀ j k, 0 ≤ P.coeff j * P.coeff k * mom α s (j + k) := fun j k =>
    mul_nonneg (mul_nonneg (h0 j) (h0 k)) (hm _).le
  have low : ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      P.coeff (j + 1) * P.coeff (k + 1) * mom α s (j + k + 2) ≤ normSq α s P := by
    rw [normSq_eq hα hs (Nat.lt_succ_of_le hP), Finset.sum_range_succ']
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_nonneg fun k _ => hn' _ k)
    rw [Finset.sum_range_succ']
    refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (hn' _ _)
    rw [show j + 1 + (k + 1) = j + k + 2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low hK0)
  rw [normSq_eq hα hs hd, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hj hk
  rw [coeff_derivative, coeff_derivative]
  have h1 := H_mul_mom hα hs (j + k)
  have h2 := mul_le_mul_of_nonneg_right (hK (j + k + 2) (by omega) (by omega)) (hm (j + k + 2)).le
  have h3 : ((j : ℝ) + 1) * (k + 1) * mom α s (j + k) ≤ K * mom α s (j + k + 2) := by
    refine le_trans ?_ h2
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (hm _).le
    push_cast
    nlinarith [sq_nonneg ((j : ℝ) - k)]
  calc _ = P.coeff (j + 1) * P.coeff (k + 1) * (((j : ℝ) + 1) * (k + 1) * mom α s (j + k)) := by ring
    _ ≤ P.coeff (j + 1) * P.coeff (k + 1) * (K * mom α s (j + k + 2)) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (h0 _) (h0 _))
    _ = _ := by ring

/-- Every upper bound of the quotients is at least `H_{2m}`, `1 ≤ m ≤ n`: take `x^m + ε x^n`. -/
lemma lower {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {K : ℝ} (hK : K ∈ upperBounds (ratios n α s)) :
    H (2 * m) α s ≤ K := by
  have hm := mom_pos hα hs
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  have main : ∀ ε : ℝ, 0 < ε → 
      ((i : ℝ) + 1) ^ 2 * mom α s (i + i) ≤
        K * (mom α s (i + 1 + (i + 1)) + 2 * ε * mom α s (i + 1 + (l + 1)) + ε ^ 2 * mom α s (l + 1 + (l + 1))) := by
    intro ε hε
    let P : ℝ[X] := X ^ (i + 1) + C ε * X ^ (l + 1)
    have hc : ∀ k, P.coeff k = (if k = i + 1 then 1 else 0) + ε * (if k = l + 1 then 1 else 0) := by
      intro k; simp [P, coeff_X_pow]
    have h0 : ∀ k, 0 ≤ P.coeff k := by
      intro k; rw [hc]; have := hε.le; split_ifs <;> simp <;> linarith
    have hdeg : P.natDegree ≤ l + 1 := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
      rw [hc, if_neg (by omega), if_neg (by omega)]; simp
    have hlead : P.coeff (l + 1) ≠ 0 := by
      rw [hc, if_pos rfl]; split_ifs <;> simp <;> linarith
    have hnd : P.natDegree = l + 1 := le_antisymm hdeg (le_natDegree_of_ne_zero hlead)
    have hP0 : P ≠ 0 := fun h => hlead (by rw [h]; simp)
    have hW : P ∈ W (l + 1) := ⟨by rw [degree_eq_natDegree hP0, hnd], h0⟩
    have hpos := normSq_pos hα hs hP0 h0
    have h1 : normSq α s (derivative P) ≤ K * normSq α s P := (div_le_iff₀ hpos).1 (hK ⟨P, hW, rfl⟩)
    have e1 : normSq α s P = mom α s (i + 1 + (i + 1)) + 2 * ε * mom α s (i + 1 + (l + 1)) +
        ε ^ 2 * mom α s (l + 1 + (l + 1)) := by
      rw [normSq_eq hα hs (Nat.lt_succ_of_le hdeg)]
      simp only [hc]
      have a1 : i + 1 ∈ Finset.range (l + 1).succ := by simp; omega
      have a2 : l + 1 ∈ Finset.range (l + 1).succ := by simp
      simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_ite_eq', a1, a2, if_true]
      rw [show l + 1 + (i + 1) = i + 1 + (l + 1) by ring]; ring
    have e2 : ((i : ℝ) + 1) ^ 2 * mom α s (i + i) ≤ normSq α s (derivative P) := by
      have hd : (derivative P).natDegree < l + 1 := lt_of_le_of_lt (natDegree_derivative_le P) (by omega)
      rw [normSq_eq hα hs hd]
      have hdc : ∀ k, 0 ≤ (derivative P).coeff k := fun k => by
        rw [coeff_derivative]; exact mul_nonneg (h0 _) (by positivity)
      have hn : ∀ j k, 0 ≤ (derivative P).coeff j * (derivative P).coeff k * mom α s (j + k) := fun j k =>
        mul_nonneg (mul_nonneg (hdc j) (hdc k)) (hm _).le
      have hi : i ∈ Finset.range (l + 1) := by simp; omega
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun k _ => hn j k) hi)
      refine le_trans ?_ (Finset.single_le_sum (fun k _ => hn i k) hi)
      refine mul_le_mul_of_nonneg_right ?_ (hm _).le
      have : (i : ℝ) + 1 ≤ (derivative P).coeff i := by
        rw [coeff_derivative, hc, if_pos rfl]
        have : 0 ≤ ε * (if i + 1 = l + 1 then (1 : ℝ) else 0) := by
          have := hε.le; split_ifs <;> simp; linarith
        nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
      nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    rw [e1] at h1; exact e2.trans h1
  have hlim : Tendsto (fun ε : ℝ => K * (mom α s (i + 1 + (i + 1)) + 2 * ε * mom α s (i + 1 + (l + 1)) +
      ε ^ 2 * mom α s (l + 1 + (l + 1)))) (𝓝[>] 0) (𝓝 (K * mom α s (i + 1 + (i + 1)))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous (fun ε : ℝ => K * (mom α s (i + 1 + (i + 1)) + 2 * ε * mom α s (i + 1 + (l + 1)) +
      ε ^ 2 * mom α s (l + 1 + (l + 1)))) := by fun_prop
    simpa using this.tendsto 0
  have h1 := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using main ε hε)
  have h2 := H_mul_mom hα hs (i + i)
  rw [show i + 1 + (i + 1) = i + i + 2 by ring] at h1
  rw [show 2 * (i + 1) = i + i + 2 by ring]
  refine le_of_mul_le_mul_right ?_ (hm (i + i + 2))
  rw [h2]
  refine le_trans (le_of_eq ?_) h1
  push_cast; ring

end

/-- For `s ≥ 1` the largest `H_k`, `2 ≤ k ≤ 2n`, is at an end. -/
lemma H_le_max {α s : ℝ} (hα : -1 < α) (hs : 1 ≤ s) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ 2 * n) :
    H k α s ≤ max (H 2 α s) (H (2 * n) α s) := by
  have hs0 : 0 < s := by linarith
  have hlog : ∀ j : ℕ, 2 ≤ j → log (H j α s) =
      2 * log j + log (Gamma (1 / s * j + (α - 1) / s)) - log (Gamma (1 / s * j + (α - 1) / s + 2 * (1 / s)))
        - log 4 := by
    intro j hj
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have g1 : 0 < Gamma ((α + j - 1) / s) := Gamma_pos_of_pos (div_pos (by linarith) hs0)
    have g2 : 0 < Gamma ((α + j + 1) / s) := Gamma_pos_of_pos (div_pos (by linarith) hs0)
    rw [H, log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity), log_div g1.ne' g2.ne',
      log_pow, show 1 / s * (j : ℝ) + (α - 1) / s = (α + j - 1) / s by ring,
      show (α + (j : ℝ) - 1) / s + 2 * (1 / s) = (α + j + 1) / s by ring]
    push_cast; ring
  have hn : 1 ≤ n := by omega
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hkn' : (k : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast hkn
  have := gamma_le_max (b := 1 / s) (p := (α - 1) / s) (a := 2) (c := (2 * n : ℕ)) (x := k)
    (by positivity) ((div_le_one hs0).2 hs) two_pos
    (by rw [show 1 / s * 2 + (α - 1) / s = (α + 1) / s by ring]; exact div_pos (by linarith) hs0)
    (hk2'.trans hkn') ⟨hk2', hkn'⟩
  have p1 := H_pos hα hs0 hk2
  have p2 := H_pos hα hs0 (le_refl 2)
  have p3 := H_pos hα hs0 (show 2 ≤ 2 * n by omega)
  have l1 := hlog k hk2
  have l2 := hlog 2 le_rfl
  have l3 := hlog (2 * n) (by omega)
  rcases le_max_iff.1 this with h | h
  · exact le_max_of_le_left ((log_le_log_iff p1 p2).1 (by rw [l1, l2]; push_cast at h ⊢; linarith))
  · exact le_max_of_le_right ((log_le_log_iff p1 p3).1 (by rw [l1, l3]; push_cast at h ⊢; linarith))

/-- **The best constant for `s ≥ 1`.** -/
theorem isLUB_max {α s : ℝ} (hα : -1 < α) (hs : 1 ≤ s) {n : ℕ} (hn : 1 ≤ n) :
    IsLUB (ratios n α s) (max (H 2 α s) (H (2 * n) α s)) := by
  have hs0 : 0 < s := by linarith
  refine ⟨?_, fun K hK => max_le (lower hα hs0 (m := 1) le_rfl hn hK) (lower hα hs0 hn le_rfl hK)⟩
  rintro r ⟨P, hP, rfl⟩
  have hP0 : P ≠ 0 := by
    rintro rfl; have := hP.1; simp at this
  exact (div_le_iff₀ (normSq_pos hα hs0 hP0 hP.2)).2
    (upper hα hs0 hn (fun k h1 h2 => H_le_max hα hs h1 h2) (natDegree_le_of_degree_le hP.1.le) hP.2)

/-! ### The threshold -/

/-- `log Γ` -/
noncomputable def L (x : ℝ) : ℝ := log (Gamma x)

lemma L_add_one {x : ℝ} (hx : 0 < x) : L (x + 1) = L x + log x := by
  unfold L
  rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne', add_comm]

lemma L_diff_le {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : L (x + c) - L x ≤ c * log (x + c) := by
  have h := convexOn_log_Gamma.slope_mono_adjacent (x := x) (y := x + c) (z := x + c + 1)
    (mem_Ioi.2 hx) (mem_Ioi.2 (by linarith)) (by linarith) (by linarith)
  have h1 := L_add_one (x := x + c) (by linarith)
  simp only [L] at h1 ⊢
  simp only [Function.comp_apply, h1] at h
  rw [show x + c - x = c by ring, show x + c + 1 - (x + c) = 1 by ring, div_one, div_le_iff₀ hc] at h
  linarith

lemma le_L_diff {x c : ℝ} (hx : 1 < x) (hc : 0 < c) : c * log (x - 1) ≤ L (x + c) - L x := by
  have h := convexOn_log_Gamma.slope_mono_adjacent (x := x - 1) (y := x) (z := x + c)
    (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith) (by linarith)
  have h1 := L_add_one (x := x - 1) (by linarith)
  rw [show x - 1 + 1 = x by ring] at h1
  simp only [L] at h1 ⊢
  simp only [Function.comp_apply, h1] at h
  rw [show x - (x - 1) = 1 by ring, show x + c - x = c by ring, div_one, le_div_iff₀ hc] at h
  rw [h1]
  linarith

/-- The logarithm of `Γ(u)Γ(u+δ+c) / (Γ(u+c)Γ(u+δ))`. -/
noncomputable def Q (c δ u : ℝ) : ℝ := L u + L (u + δ + c) - L (u + c) - L (u + δ)

lemma term_lt {c δ u v : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hu : 0 < u) (huv : u < v) :
    log (v + c) + log (v + δ) - log v - log (v + δ + c) <
      log (u + c) + log (u + δ) - log u - log (u + δ + c) := by
  have hv : 0 < v := hu.trans huv
  have e : ∀ x, 0 < x → log (x + c) + log (x + δ) - log x - log (x + δ + c) =
      log (1 + c * δ / (x * (x + δ + c))) := by
    intro x hx
    have h1 : x + c ≠ 0 := by positivity
    have h2 : x + δ ≠ 0 := by positivity
    have h3 : x + δ + c ≠ 0 := by positivity
    rw [← log_mul h1 h2, ← log_div (mul_ne_zero h1 h2) hx.ne', ← log_div (div_ne_zero (mul_ne_zero h1 h2) hx.ne') h3]
    congr 1
    field_simp
    ring
  rw [e u hu, e v hv]
  refine log_lt_log (by positivity) ?_
  have : c * δ / (v * (v + δ + c)) < c * δ / (u * (u + δ + c)) := by
    refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
    exact mul_lt_mul'' huv (by linarith) hu.le (by positivity)
  linarith

lemma Q_le {c δ u v : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hu : 0 < u) (huv : u ≤ v) : Q c δ v ≤ Q c δ u := by
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  have hlim : ∀ x, 0 < x → Tendsto (fun N => logGammaSeq x N + logGammaSeq (x + δ + c) N
      - logGammaSeq (x + c) N - logGammaSeq (x + δ) N) atTop (𝓝 (Q c δ x)) := fun x hx =>
    (((tendsto_seq hx).add (tendsto_seq (by positivity))).sub (tendsto_seq (by positivity))).sub
      (tendsto_seq (by positivity))
  refine le_of_tendsto_of_tendsto' (hlim v (hu.trans huv)) (hlim u hu) fun N => ?_
  have e : ∀ x, logGammaSeq x N + logGammaSeq (x + δ + c) N - logGammaSeq (x + c) N - logGammaSeq (x + δ) N =
      ∑ m ∈ Finset.range (N + 1), (log (x + m + c) + log (x + m + δ) - log (x + m) - log (x + m + δ + c)) := by
    intro x
    simp only [logGammaSeq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : ∀ m : ℕ, log (x + (m : ℝ) + c) = log (x + c + m) := fun m => by congr 1; ring
    have s2 : ∀ m : ℕ, log (x + (m : ℝ) + δ) = log (x + δ + m) := fun m => by congr 1; ring
    have s3 : ∀ m : ℕ, log (x + (m : ℝ) + δ + c) = log (x + δ + c + m) := fun m => by congr 1; ring
    simp only [s1, s2, s3]
    ring
  rw [e, e]
  refine Finset.sum_le_sum fun m _ => (term_lt hc hδ ?_ ?_).le
  · have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  · linarith

lemma Q_lt {c δ u v : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hu : 0 < u) (huv : u < v) : Q c δ v < Q c δ u := by
  have e : ∀ x, 0 < x → Q c δ x =
      (log (x + c) + log (x + δ) - log x - log (x + δ + c)) + Q c δ (x + 1) := by
    intro x hx
    have h1 := L_add_one hx
    have h2 := L_add_one (x := x + c) (by positivity)
    have h3 := L_add_one (x := x + δ) (by positivity)
    have h4 := L_add_one (x := x + δ + c) (by positivity)
    unfold Q
    rw [show x + 1 + δ + c = x + δ + c + 1 by ring, show x + 1 + c = x + c + 1 by ring,
      show x + 1 + δ = x + δ + 1 by ring, h1, h2, h3, h4]
    ring
  rw [e u hu, e v (hu.trans huv)]
  have h1 := term_lt hc hδ hu huv
  have h2 := Q_le hc hδ (u := u + 1) (v := v + 1) (by linarith) (by linarith)
  linarith

/-- The threshold exists. -/
lemma exists_root {c δ : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) (hδ : 0 < δ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ u, 0 < u ∧ Q c δ u = 2 * log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let g : ℝ → ℝ := fun u => Gamma (u + 1) * Gamma (u + δ + c) - n ^ 2 * u * (Gamma (u + δ) * Gamma (u + c))
  have hG : ∀ {x : ℝ}, 0 < x → ContinuousAt Gamma x := fun {x} hx =>
    (differentiableAt_Gamma fun m => by have : (0 : ℝ) ≤ m := m.cast_nonneg
                                        intro h; linarith).continuousAt
  set U : ℝ := 1 + 2 * (δ + c + 1) with hU
  have hU1 : 1 < U := by rw [hU]; linarith
  have hU0 : 0 < U := by linarith
  have hQU : Q c δ U < 2 * log n := by
    have h1 := L_diff_le (x := U + δ) (c := c) (by linarith) hc
    have h2 := le_L_diff hU1 hc
    have h3 : log (U + δ + c) - log (U - 1) = log (3 / 2) := by
      rw [← log_div (by linarith) (by linarith)]
      congr 1
      rw [hU, div_eq_div_iff (by linarith) (by norm_num)]; ring
    have h4 : log (3 / 2 : ℝ) < log n := log_lt_log (by norm_num) (by linarith)
    have h5 : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)
    have h6 : c * (log (U + δ + c) - log (U - 1)) ≤ 2 * log (3 / 2) := by
      rw [h3]; exact mul_le_mul_of_nonneg_right hc2 h5.le
    unfold Q
    linarith
  have hiff : ∀ u, 0 < u → ∃ t, 0 < t ∧ g u = t * (exp (Q c δ u) - n ^ 2) := by
    intro u hu
    have p1 := Gamma_pos_of_pos hu
    have p2 := Gamma_pos_of_pos (show 0 < u + δ + c by positivity)
    have p3 := Gamma_pos_of_pos (show 0 < u + c by positivity)
    have p4 := Gamma_pos_of_pos (show 0 < u + δ by positivity)
    refine ⟨u * (Gamma (u + δ) * Gamma (u + c)), by positivity, ?_⟩
    simp only [g, Q, L]
    rw [exp_sub, exp_sub, exp_add, exp_log p1, exp_log p2, exp_log p3, exp_log p4, Gamma_add_one hu.ne']
    field_simp
  have hn2 : exp (2 * log n) = (n : ℝ) ^ 2 := by
    rw [mul_comm, exp_mul, exp_log (by linarith)]; norm_cast
  have hcont : ContinuousOn g (Icc 0 U) := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    have k : ∀ d : ℝ, 0 < d → ContinuousAt (fun u => Gamma (u + d)) x := fun d hd =>
      ContinuousAt.comp (f := fun u => u + d) (g := Gamma) (hG (by linarith [hx.1])) (by fun_prop)
    have k1 := k 1 one_pos
    have k2 := k (δ + c) (by positivity)
    simp only [← add_assoc] at k2
    exact (k1.mul k2).sub ((continuousAt_const.mul continuousAt_id).mul ((k δ hδ).mul (k c hc)))
  have hg0 : 0 < g 0 := by
    simp only [g, zero_add, mul_zero, zero_mul, sub_zero]
    exact mul_pos (Gamma_pos_of_pos one_pos) (Gamma_pos_of_pos (by positivity))
  have hgU : g U < 0 := by
    obtain ⟨t, ht, h⟩ := hiff U hU0
    rw [h, ← hn2]
    exact mul_neg_of_pos_of_neg ht (sub_neg.2 (exp_lt_exp.2 hQU))
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc' hU0.le hcont ⟨hgU.le, hg0.le⟩
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; rw [hgu] at hg0; exact lt_irrefl _ hg0)
  refine ⟨u, hu0, ?_⟩
  obtain ⟨t, ht, h⟩ := hiff u hu0
  rw [hgu, ← hn2] at h
  have := (mul_eq_zero.1 h.symm).resolve_left ht.ne'
  exact exp_injective (sub_eq_zero.1 this)

/-- `log H_{2m} - log H_2` in terms of `Q`. -/
lemma log_H {α s : ℝ} (hα : -1 < α) (hs : 0 < s) {m : ℕ} (hm : 1 ≤ m) :
    log (H (2 * m) α s) = 2 * log m -
      (L ((α + 1) / s + (2 * m - 2) / s + 2 / s) - L ((α + 1) / s + (2 * m - 2) / s)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have g1 : 0 < Gamma ((α + (2 * m : ℕ) - 1) / s) := Gamma_pos_of_pos (div_pos (by push_cast; linarith) hs)
  have g2 : 0 < Gamma ((α + (2 * m : ℕ) + 1) / s) := Gamma_pos_of_pos (div_pos (by push_cast; linarith) hs)
  rw [H, show (((2 * m : ℕ) : ℝ)) ^ 2 / 4 = (m : ℝ) ^ 2 by push_cast; ring,
    log_mul (by positivity) (div_pos g1 g2).ne', log_div g1.ne' g2.ne', log_pow, L, L]
  rw [show (α + 1) / s + (2 * (m : ℝ) - 2) / s + 2 / s = (α + (2 * m : ℕ) + 1) / s by push_cast; ring,
    show (α + 1) / s + (2 * (m : ℝ) - 2) / s = (α + (2 * m : ℕ) - 1) / s by push_cast; ring]
  push_cast; ring

lemma log_H_sub {α s : ℝ} (hα : -1 < α) (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    log (H 2 α s) - log (H (2 * n) α s) = Q (2 / s) ((2 * n - 2) / s) ((α + 1) / s) - 2 * log n := by
  have h1 := log_H hα hs hn
  have h2 := log_H hα hs (le_refl 1)
  rw [mul_one] at h2
  rw [h1, h2, Q]
  simp only [Nat.cast_one, mul_one, sub_self, zero_div, add_zero, log_one, mul_zero]
  ring

/-- `α` solves the equation of the conjecture:
`Γ((α+1)/s) / Γ((α+3)/s) = n² Γ((α+2n-1)/s) / Γ((α+2n+1)/s)`. -/
def IsRoot (n : ℕ) (s α : ℝ) : Prop :=
  Gamma ((α + 1) / s) / Gamma ((α + 3) / s) =
    (n : ℝ) ^ 2 * (Gamma ((α + 2 * n - 1) / s) / Gamma ((α + 2 * n + 1) / s))

lemma isRoot_iff (n : ℕ) (s α : ℝ) : IsRoot n s α ↔ H 2 α s = H (2 * n) α s := by
  have e1 : H 2 α s = Gamma ((α + 1) / s) / Gamma ((α + 3) / s) := by
    unfold H
    rw [show α + ((2 : ℕ) : ℝ) - 1 = α + 1 by push_cast; ring, show α + ((2 : ℕ) : ℝ) + 1 = α + 3 by push_cast; ring]
    norm_num
  have e2 : H (2 * n) α s = (n : ℝ) ^ 2 * (Gamma ((α + 2 * n - 1) / s) / Gamma ((α + 2 * n + 1) / s)) := by
    unfold H; push_cast; ring
  rw [e1, e2, IsRoot]

/-- **The conjecture of G. V. Milovanović and R. Ž. Đorđević (1986).** Let `s ≥ 1` and `n ≥ 2`. The equation has
exactly one root `αn > -1`. The best constant is `H_2(α; s)` for `-1 < α ≤ αn` and `H_{2n}(α; s)` for `α ≥ αn`. -/
theorem conjecture {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : 2 ≤ n) :
    ∃ αn : ℝ, (-1 < αn ∧ IsRoot n s αn) ∧ (∀ β, -1 < β → IsRoot n s β → β = αn) ∧
      ∀ α, -1 < α → (α ≤ αn → bestC n α s = H 2 α s) ∧ (αn ≤ α → bestC n α s = H (2 * n) α s) := by
  have hs0 : 0 < s := by linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hc : 0 < 2 / s := by positivity
  have hδ : 0 < (2 * n - 2) / s := div_pos (by linarith) hs0
  obtain ⟨u, hu, hQ⟩ := exists_root hc ((div_le_iff₀ hs0).2 (by linarith)) hδ hn
  have hau : (s * u - 1 + 1) / s = u := by field_simp; ring
  have ha : -1 < s * u - 1 := by have := mul_pos hs0 hu; linarith
  have hC : ∀ α, -1 < α → bestC n α s = max (H 2 α s) (H (2 * n) α s) := fun α hα =>
    (isLUB_max hα hs hn1).csSup_eq ⟨_, X ^ n, ⟨by simp, fun k => by rw [coeff_X_pow]; split_ifs <;> simp⟩, rfl⟩
  have pos1 : ∀ α, -1 < α → 0 < H 2 α s := fun α hα => H_pos hα hs0 le_rfl
  have pos2 : ∀ α, -1 < α → 0 < H (2 * n) α s := fun α hα => H_pos hα hs0 (by omega)
  have mono : ∀ α β : ℝ, α < β → (α + 1) / s < (β + 1) / s := fun α β h =>
    div_lt_div_of_pos_right (by linarith) hs0
  have pu : ∀ α : ℝ, -1 < α → 0 < (α + 1) / s := fun α h => div_pos (by linarith) hs0
  have hlt1 : ∀ α, -1 < α → α < s * u - 1 → H (2 * n) α s < H 2 α s := by
    intro α hα h
    have h1 := Q_lt hc hδ (pu α hα) (mono _ _ h)
    rw [hau, hQ] at h1
    have h2 := log_H_sub hα hs0 hn1
    exact (log_lt_log_iff (pos2 α hα) (pos1 α hα)).1 (by linarith)
  have hlt2 : ∀ α, -1 < α → s * u - 1 < α → H 2 α s < H (2 * n) α s := by
    intro α hα h
    have h1 := Q_lt hc hδ (pu _ ha) (mono _ _ h)
    rw [hau, hQ] at h1
    have h2 := log_H_sub hα hs0 hn1
    exact (log_lt_log_iff (pos1 α hα) (pos2 α hα)).1 (by linarith)
  have heq : H 2 (s * u - 1) s = H (2 * n) (s * u - 1) s := by
    have h2 := log_H_sub ha hs0 hn1
    rw [hau, hQ, sub_self] at h2
    exact log_injOn_pos (pos1 _ ha) (pos2 _ ha) (sub_eq_zero.1 h2)
  refine ⟨s * u - 1, ⟨ha, (isRoot_iff _ _ _).2 heq⟩, fun β hβ hr => ?_, fun α hα => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [isRoot_iff] at hr
    rcases lt_trichotomy β (s * u - 1) with h | h | h
    · exact absurd hr (hlt1 β hβ h).ne'
    · exact h
    · exact absurd hr (hlt2 β hβ h).ne
  · rw [hC α hα]
    rcases h.eq_or_lt with rfl | h
    · rw [← heq, max_self]
    · exact max_eq_left (hlt1 α hα h).le
  · rw [hC α hα]
    rcases h.eq_or_lt with rfl | h
    · rw [heq, max_self]
    · exact max_eq_right (hlt2 α hα h).le

/-! ### The case `s < 1` -/

/-- For every `0 < s < 1` the formula is false for some `α` and `n`: some quotient is larger than both values. -/
theorem false_of_lt_one {s : ℝ} (hs0 : 0 < s) (hs : s < 1) :
    ∃ α : ℝ, -1 < α ∧ ∃ n : ℕ, 2 ≤ n ∧ ∃ r ∈ ratios n α s, max (H 2 α s) (H (2 * n) α s) < r := by
  set c := 2 / s with hc
  have hc2 : 2 < c := by rw [hc, lt_div_iff₀ hs0]; linarith
  have hlog : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm2, hm⟩ := ((eventually_ge_atTop 1).and (hlog.eventually_gt_atTop (c * log 3))).exists
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm2
  -- `u = (α+1)/s = c m + 1`
  set u := c * m + 1 with hu
  have hcm : c ≤ c * m := by nlinarith
  have hu1 : 1 < u := by rw [hu]; nlinarith
  set A := c * log (u + (2 * m - 2) / s + c) with hA
  obtain ⟨n, hn2, hn⟩ := ((eventually_ge_atTop (m + 1)).and
    (hlog.eventually_gt_atTop ((A - 2 * log m) / (c - 2)))).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have ha : -1 < s * u - 1 := by have := mul_pos hs0 (by linarith : 0 < u); linarith
  have hau : (s * u - 1 + 1) / s = u := by field_simp; ring
  have h1 := log_H ha hs0 (le_refl 1)
  have h2 := log_H ha hs0 hm2
  have h3 := log_H ha hs0 (show 1 ≤ n by omega)
  rw [hau] at h1 h2 h3
  have dm : 0 ≤ (2 * (m : ℝ) - 2) / s := div_nonneg (by linarith) hs0.le
  have dn : 0 ≤ (2 * (n : ℝ) - 2) / s := div_nonneg (by linarith) hs0.le
  have hpos := fun k hk => H_pos ha hs0 (k := k) hk
  have b2 := L_diff_le (x := u + (2 * m - 2) / s) (c := c) (by linarith) (by linarith)
  have key1 : H 2 (s * u - 1) s < H (2 * m) (s * u - 1) s := by
    refine (log_lt_log_iff (hpos _ le_rfl) (hpos _ (by omega))).1 ?_
    have b1 := le_L_diff hu1 (by linarith : 0 < c)
    simp only [Nat.cast_one, mul_one, sub_self, zero_div, add_zero, log_one, mul_zero] at h1
    rw [h1, h2]
    have e1 : u - 1 = c * m := by rw [hu]; ring
    have e2 : u + (2 * m - 2) / s + c ≤ 3 * (c * m) := by
      have : (2 * (m : ℝ) - 2) / s = c * m - c := by rw [hc]; ring
      rw [this, hu]; nlinarith
    have b3 : log (u + (2 * m - 2) / s + c) ≤ log 3 + log (c * m) := by
      rw [← log_mul (by norm_num) (by nlinarith)]
      exact log_le_log (by linarith) e2
    rw [e1] at b1
    have b4 := mul_le_mul_of_nonneg_left b3 (by linarith : 0 ≤ c)
    have : 0 < c * log 3 := mul_pos (by linarith) (log_pos (by norm_num))
    rw [mul_add] at b4
    linarith
  have key2 : H (2 * n) (s * u - 1) s < H (2 * m) (s * u - 1) s := by
    refine (log_lt_log_iff (hpos _ (by omega)) (hpos _ (by omega))).1 ?_
    have b1 := le_L_diff (x := u + (2 * n - 2) / s) (c := c) (by linarith) (by linarith)
    rw [h2, h3]
    have b3 : log n ≤ log (u + (2 * n - 2) / s - 1) := by
      refine log_le_log (by linarith) ?_
      have : (2 * (n : ℝ) - 2) / s = c * n - c := by rw [hc]; ring
      have h4 : 2 * (n : ℝ) ≤ c * n := mul_le_mul_of_nonneg_right hc2.le (by linarith)
      rw [this, hu]; linarith
    have b4 := mul_le_mul_of_nonneg_left b3 (by linarith : 0 ≤ c)
    have b5 := (div_lt_iff₀ (by linarith : 0 < c - 2)).1 hn
    rw [mul_sub] at b5
    linarith
  refine ⟨s * u - 1, ha, n, by omega, ?_⟩
  by_contra hcon
  push Not at hcon
  have := lower ha hs0 hm2 (by omega : m ≤ n) (K := max _ _) (fun r hr => hcon r hr)
  exact absurd this (not_le.2 (max_lt key1 key2))
/-! ### All `s > 0`: the best constant is always reached by a power of `x` -/

/-- `2 (log Γ(x+δ) - log Γ(x+δ+c))` is at most the sum of the same differences at `x` and at `x + 2δ`. -/
lemma mid {c δ x : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) (hx : 0 < x) :
    2 * (L (x + δ) - L (x + δ + c)) ≤ (L x - L (x + c)) + (L (x + 2 * δ) - L (x + 2 * δ + c)) := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp only [mul_zero, add_zero]; linarith
  have h := Q_le (v := x + δ) hc hδ hx (by linarith)
  unfold Q at h
  rw [show x + δ + δ = x + 2 * δ by ring] at h
  linarith

/-- One mixed term, for all `s > 0`: it needs only `H_{2j+2}` and `H_{2k+2}`, not `H_{j+k+2}`. -/
lemma mixed {α s K : ℝ} (hα : -1 < α) (hs : 0 < s) {j k : ℕ} (hjk : j ≤ k)
    (h1 : H (2 * (j + 1)) α s ≤ K) (h2 : H (2 * (k + 1)) α s ≤ K) :
    ((j : ℝ) + 1) * (k + 1) * mom α s (j + k) ≤ K * mom α s (j + k + 2) := by
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have p1 := H_pos hα hs (show 2 ≤ 2 * (j + 1) by omega)
  have p2 := H_pos hα hs (show 2 ≤ 2 * (k + 1) by omega)
  have hK : 0 < K := p1.trans_le h1
  have l1 := log_le_log p1 h1
  have l2 := log_le_log p2 h2
  rw [log_H hα hs (by omega)] at l1 l2
  have hx : 0 < (α + 1) / s + 2 * j / s := add_pos_of_pos_of_nonneg (div_pos (by linarith) hs) (by positivity)
  have hm := mid (c := 2 / s) (δ := (k - j) / s) (by positivity) (div_nonneg (by linarith) hs.le) hx
  have g1 : 0 < Gamma ((α + (j + k : ℕ) + 1) / s) := Gamma_pos_of_pos (div_pos (by push_cast; linarith) hs)
  have g2 : 0 < Gamma ((α + (j + k + 2 : ℕ) + 1) / s) := Gamma_pos_of_pos (div_pos (by push_cast; linarith) hs)
  have e1 : (α + 1) / s + (2 * ((j + 1 : ℕ) : ℝ) - 2) / s = (α + 1) / s + 2 * j / s := by push_cast; ring
  have e2 : (α + 1) / s + (2 * ((k + 1 : ℕ) : ℝ) - 2) / s = (α + 1) / s + 2 * j / s + 2 * ((k - j) / s) := by
    push_cast; ring
  have e3 : (α + 1) / s + 2 * j / s + (k - j) / s = (α + (j + k : ℕ) + 1) / s := by push_cast; ring
  have e4 : (α + (j + k : ℕ) + 1) / s + 2 / s = (α + (j + k + 2 : ℕ) + 1) / s := by push_cast; ring
  rw [e1] at l1
  rw [e2] at l2
  rw [e3, e4] at hm
  push_cast at l1 l2
  have key : ((j : ℝ) + 1) * (k + 1) * Gamma ((α + (j + k : ℕ) + 1) / s) ≤
      K * Gamma ((α + (j + k + 2 : ℕ) + 1) / s) := by
    refine (log_le_log_iff (by positivity) (by positivity)).1 ?_
    rw [log_mul (by positivity) g1.ne', log_mul (by positivity) (by positivity), log_mul hK.ne' g2.ne']
    unfold L at *
    linarith
  unfold mom
  calc _ = (1 / s) * (((j : ℝ) + 1) * (k + 1) * Gamma ((α + (j + k : ℕ) + 1) / s)) := by ring
    _ ≤ (1 / s) * (K * Gamma ((α + (j + k + 2 : ℕ) + 1) / s)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- The upper bound with any constant above the values of the powers `x, x², …, xⁿ`, for all `s > 0`. -/
lemma upper_all {α s : ℝ} (hα : -1 < α) (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) {K : ℝ}
    (hK : ∀ m, 1 ≤ m → m ≤ n → H (2 * m) α s ≤ K) {P : ℝ[X]} (hP : P.natDegree ≤ n) (h0 : ∀ k, 0 ≤ P.coeff k) :
    normSq α s (derivative P) ≤ K * normSq α s P := by
  have hm := mom_pos hα hs
  have hK0 : 0 ≤ K := (H_pos hα hs (by norm_num)).le.trans (hK 1 le_rfl hn)
  have hd : (derivative P).natDegree < n := lt_of_le_of_lt (natDegree_derivative_le P) (by omega)
  have hn' : ∀ j k, 0 ≤ P.coeff j * P.coeff k * mom α s (j + k) := fun j k =>
    mul_nonneg (mul_nonneg (h0 j) (h0 k)) (hm _).le
  have low : ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      P.coeff (j + 1) * P.coeff (k + 1) * mom α s (j + k + 2) ≤ normSq α s P := by
    rw [normSq_eq hα hs (Nat.lt_succ_of_le hP), Finset.sum_range_succ']
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_nonneg fun k _ => hn' _ k)
    rw [Finset.sum_range_succ']
    refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (hn' _ _)
    rw [show j + 1 + (k + 1) = j + k + 2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low hK0)
  rw [normSq_eq hα hs hd, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hj hk
  rw [coeff_derivative, coeff_derivative]
  have h3 : ((j : ℝ) + 1) * (k + 1) * mom α s (j + k) ≤ K * mom α s (j + k + 2) := by
    rcases le_total j k with h | h
    · exact mixed hα hs h (hK _ (by omega) (by omega)) (hK _ (by omega) (by omega))
    · have := mixed hα hs h (hK _ (by omega) (by omega)) (hK _ (by omega) (by omega))
      rw [add_comm k j] at this
      linarith
  calc _ = P.coeff (j + 1) * P.coeff (k + 1) * (((j : ℝ) + 1) * (k + 1) * mom α s (j + k)) := by ring
    _ ≤ P.coeff (j + 1) * P.coeff (k + 1) * (K * mom α s (j + k + 2)) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (h0 _) (h0 _))
    _ = _ := by ring

/-- **The best constant for all `s > 0`.** It is the largest one of the values `H_2, H_4, …, H_{2n}` of the powers
`x, x², …, xⁿ`. -/
theorem best_all {α s : ℝ} (hα : -1 < α) (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ (∀ j, 1 ≤ j → j ≤ n → H (2 * j) α s ≤ H (2 * m) α s) ∧
      IsLUB (ratios n α s) (H (2 * m) α s) ∧ bestC n α s = H (2 * m) α s := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) (fun m => H (2 * m) α s) ⟨1, by simp [hn]⟩
  rw [Finset.mem_Icc] at hm
  have hmax' : ∀ j, 1 ≤ j → j ≤ n → H (2 * j) α s ≤ H (2 * m) α s := fun j h1 h2 => hmax j (by simp [h1, h2])
  have hL : IsLUB (ratios n α s) (H (2 * m) α s) := by
    refine ⟨?_, fun K hK => lower hα hs hm.1 hm.2 hK⟩
    rintro r ⟨P, hP, rfl⟩
    have hP0 : P ≠ 0 := by
      rintro rfl; have := hP.1; simp at this
    exact (div_le_iff₀ (normSq_pos hα hs hP0 hP.2)).2
      (upper_all hα hs hn hmax' (natDegree_le_of_degree_le hP.1.le) hP.2)
  exact ⟨m, hm.1, hm.2, hmax', hL,
    hL.csSup_eq ⟨_, X ^ n, ⟨by simp, fun k => by rw [coeff_X_pow]; split_ifs <;> simp⟩, rfl⟩⟩

end MarkovNonneg

#print axioms MarkovNonneg.isLUB_max
#print axioms MarkovNonneg.conjecture
#print axioms MarkovNonneg.false_of_lt_one
#print axioms MarkovNonneg.best_all
