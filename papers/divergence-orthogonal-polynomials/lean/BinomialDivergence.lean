import Mathlib

/-!
# A quadratic lower bound for the divergence from a binomial law

Conjecture 3.4 of P. Harremoës and F. Matúš (Kybernetika 56 (2020), 1111-1132), for all `n ≥ 2` and `0 < p < 1`:
if `K` is the normalised second Kravchuk polynomial and `P` a probability vector on `{0, ..., n}` with `E_P K ≤ 0`, then
`D(P ‖ bin(n,p)) ≥ (E_P K)² / 2`.

Also: Conjecture 17 of P. Harremoës, O. Johnson and I. Kontoyiannis (arXiv:1601.04255) is false for `k = 3`.
-/

open Finset Real

namespace BinomialDivergence

/-! ## 1. Definitions -/

/-- The weight of `x` under the binomial law with parameters `n` and `p`. -/
noncomputable def binWeight (n : ℕ) (p : ℝ) (x : ℕ) : ℝ := n.choose x * p ^ x * (1 - p) ^ (n - x)

/-- The normalised second Kravchuk polynomial. See `kravchuk_normalised` for the properties that characterise it. -/
noncomputable def K (n : ℕ) (p x : ℝ) : ℝ :=
  ((x - n * p) ^ 2 - (1 - 2 * p) * (x - n * p) - n * p * (1 - p)) / (p * (1 - p) * √(2 * n * (n - 1)))

/-- `P` is a probability vector on the finite set `s`. -/
def IsProb (s : Finset ℕ) (P : ℕ → ℝ) : Prop := (∀ x ∈ s, 0 ≤ P x) ∧ ∑ x ∈ s, P x = 1

/-- The mean of `f` under `P`. -/
def mean (s : Finset ℕ) (P : ℕ → ℝ) (f : ℝ → ℝ) : ℝ := ∑ x ∈ s, P x * f x

/-- The information divergence, natural logarithm. A term with `P x = 0` is `0`. -/
noncomputable def divergence (s : Finset ℕ) (P Q : ℕ → ℝ) : ℝ := ∑ x ∈ s, P x * log (P x / Q x)

/-! ## 2. Four inequalities for the exponential function -/

lemma mono_of_deriv {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (h0 : ∀ x, 0 ≤ x → 0 ≤ f' x)
    {y : ℝ} (hy : 0 ≤ y) : f 0 ≤ f y := by
  have : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (h x).continuousAt.continuousWithinAt
    · exact fun x _ => (h x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(h x).deriv]
      exact h0 x (le_of_lt hx)
  exact this (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy

lemma hd_neg (r x : ℝ) : HasDerivAt (fun y => exp (-(y * r))) (-r * exp (-(x * r))) x := by
  have h : HasDerivAt (fun y : ℝ => -(y * r)) (-r) x := (hasDerivAt_mul_const (x := x) r).neg
  simpa [mul_comm] using h.exp

/-- `d(y) = 1 - e^(-y) - y e^(-y)` -/
noncomputable def d (y : ℝ) : ℝ := 1 - exp (-y) - y * exp (-y)

lemma hd_d (x : ℝ) : HasDerivAt d (x * exp (-x)) x := by
  have h := hd_neg 1 x
  simp only [mul_one] at h
  have h2 := ((hasDerivAt_const x (1 : ℝ)).sub h).sub ((hasDerivAt_id x).mul h)
  refine h2.congr_deriv ?_
  simp only [id]; ring

lemma d_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ d y := by
  have := mono_of_deriv hd_d (fun x hx => mul_nonneg hx (exp_pos _).le) hy
  simpa [d] using this

lemma d_le {y : ℝ} (hy : 0 ≤ y) : d y ≤ y ^ 2 / 2 := by
  have h : ∀ x : ℝ, HasDerivAt (fun y => y ^ 2 / 2 - d y) (x - x * exp (-x)) x := by
    intro x
    refine (((hasDerivAt_pow 2 x).div_const 2).sub (hd_d x)).congr_deriv ?_
    norm_num
  have := mono_of_deriv h (fun x hx => by
    have : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
    nlinarith) hy
  simp only [d] at this ⊢
  norm_num at this
  linarith

/-- The tangent of `(1 - e^(-yr))/r` at `r = 1`. -/
lemma tangent {y : ℝ} (hy : 0 ≤ y) {r : ℝ} (hr : 0 ≤ r) :
    exp (-(y * r)) ≤ 1 - r * (1 - exp (-y)) + r * (r - 1) * d y := by
  have h : ∀ x : ℝ, HasDerivAt (fun y => 1 - r * (1 - exp (-(y * 1))) + r * (r - 1) * d y - exp (-(y * r)))
      (r * (exp (-(x * r)) - exp (-x) * (1 - (r - 1) * x))) x := by
    intro x
    have h1 := hd_neg 1 x
    refine ((((((hasDerivAt_const x (1 : ℝ)).sub h1).const_mul r).const_sub 1).add
      ((hd_d x).const_mul (r * (r - 1)))).sub (hd_neg r x)).congr_deriv ?_
    simp only [mul_one]; ring
  have := mono_of_deriv h (fun x hx => by
    apply mul_nonneg hr
    have e : exp (-(x * r)) = exp (-x) * exp (-((r - 1) * x)) := by rw [← exp_add]; ring_nf
    have := add_one_le_exp (-((r - 1) * x))
    rw [e]
    nlinarith [exp_pos (-x)]) hy
  simp [d] at this
  simp only [d]
  linarith

/-- The convexity estimate for negative values. -/
lemma negative_part {y : ℝ} (hy : 0 ≤ y) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    exp (y * r) - 1 - y * r ≤ r ^ 2 * (exp y - 1 - y) := by
  have h : ∀ x : ℝ, HasDerivAt (fun y => r ^ 2 * (exp y - 1 - y) - (exp (y * r) - 1 - y * r))
      (r ^ 2 * (exp x - 1) - (r * exp (x * r) - r)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y * r) r x := by simpa using (hasDerivAt_id x).mul_const r
    refine ((((((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).const_mul (r ^ 2))).sub
      ((h1.exp.sub_const 1).sub h1)).congr_deriv ?_
    ring
  have := mono_of_deriv h (fun x hx => by
    have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ x) (sub_nonneg.2 hr1) hr (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hc
    rw [mul_comm r x] at hc
    nlinarith) hy
  simp at this
  linarith

lemma sinh_mul_le {x : ℝ} (hx : 0 ≤ x) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) : sinh (x * r) ≤ r * sinh x := by
  have h : ∀ x : ℝ, HasDerivAt (fun y => r * sinh y - sinh (y * r)) (r * cosh x - r * cosh (x * r)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y * r) r x := by simpa using (hasDerivAt_id x).mul_const r
    refine (((hasDerivAt_sinh x).const_mul r).sub h1.sinh).congr_deriv ?_
    ring
  have := mono_of_deriv h (fun x hx => by
    have : cosh (x * r) ≤ cosh x := by
      rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg hx hr), abs_of_nonneg hx]
      nlinarith
    nlinarith) hx
  simp at this
  linarith

/-- `1 + (cosh(lt) - 1)/l² ≤ e^(t²/2)` for `l² ≤ 2`. -/
lemma cosh_bound {l t : ℝ} (hl : 0 < l) (hl2 : l ^ 2 ≤ 2) (ht : 0 ≤ t) :
    1 + (cosh (l * t) - 1) / l ^ 2 ≤ exp (t ^ 2 / 2) := by
  have s2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  have hls : l ≤ √2 := by nlinarith
  set z := t * √2 / 2 with hz
  have hz0 : 0 ≤ z := by positivity
  have h1 := sinh_mul_le hz0 (r := l / √2) (by positivity) ((div_le_one s0).2 hls)
  have e1 : z * (l / √2) = l * t / 2 := by rw [hz]; field_simp
  rw [e1] at h1
  have h0 : 0 ≤ sinh (l * t / 2) := sinh_nonneg_iff.2 (by positivity)
  have h2 : sinh (l * t / 2) ^ 2 ≤ l ^ 2 / 2 * sinh z ^ 2 := by
    calc sinh (l * t / 2) ^ 2 ≤ (l / √2 * sinh z) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = l ^ 2 / 2 * sinh z ^ 2 := by rw [mul_pow, div_pow, s2]
  have h3 : cosh (l * t) - 1 = 2 * sinh (l * t / 2) ^ 2 := by
    have : l * t = 2 * (l * t / 2) := by ring
    rw [this, cosh_two_mul, cosh_sq]; ring_nf
  have h4 : cosh z ^ 2 ≤ exp (t ^ 2 / 2) := by
    calc cosh z ^ 2 ≤ exp (z ^ 2 / 2) ^ 2 := pow_le_pow_left₀ (cosh_pos z).le (cosh_le_exp_half_sq z) 2
      _ = exp (t ^ 2 / 2) := by
        rw [← exp_nat_mul]; congr 1
        rw [hz, div_pow, mul_pow, s2]; push_cast; ring
  have h5 : (cosh (l * t) - 1) / l ^ 2 ≤ sinh z ^ 2 := by
    rw [div_le_iff₀ (by positivity), h3]; nlinarith
  have := cosh_sq z
  linarith

lemma cosh_ge {y : ℝ} (hy : 0 ≤ y) : 1 + y ^ 2 / 2 ≤ cosh y := by
  have h1 : y / 2 ≤ sinh (y / 2) := self_le_sinh_iff.2 (by linarith)
  have h2 : cosh y = 1 + 2 * sinh (y / 2) ^ 2 := by
    have : y = 2 * (y / 2) := by ring
    conv_lhs => rw [this]
    rw [cosh_two_mul, cosh_sq]; ring
  nlinarith

/-! ## 3. The lemma on the least value and the mean absolute value -/

/-- The pointwise estimate behind the lemma. Here `y = l t`. -/
lemma pointwise {l t k : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (hk : -l ≤ k) :
    exp (-t * k) ≤ 1 - t * k + k ^ 2 * (d (l * t) / l ^ 2)
      + (|k| - k) / 2 * ((exp (l * t) - 1 - l * t - d (l * t)) / l)
      + (|k| + k) / 2 * ((exp (-(l * t)) - 1 + l * t - d (l * t)) / l) := by
  have hy : 0 ≤ l * t := by positivity
  rcases le_total 0 k with h | h
  · have := tangent hy (r := k / l) (by positivity)
    have e : -(l * t * (k / l)) = -t * k := by field_simp
    rw [e] at this
    refine this.trans (le_of_eq ?_)
    rw [abs_of_nonneg h]
    field_simp; ring
  · have := negative_part hy (r := -k / l) (div_nonneg (by linarith) hl.le) ((div_le_one hl).2 (by linarith))
    have e : l * t * (-k / l) = -t * k := by field_simp
    rw [e] at this
    have hA : 0 ≤ exp (l * t) - 1 - l * t - d (l * t) := by
      have := quadratic_le_exp_of_nonneg hy
      have := d_le hy
      linarith
    have h1 : (-k / l) ^ 2 ≤ -k / l := by
      have h0 : 0 ≤ -k / l := div_nonneg (by linarith) hl.le
      have : -k / l ≤ 1 := (div_le_one hl).2 (by linarith)
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hA
    rw [abs_of_nonpos h]
    have e2 : k ^ 2 * (d (l * t) / l ^ 2) = (-k / l) ^ 2 * d (l * t) := by field_simp
    have e3 : (-k - k) / 2 * ((exp (l * t) - 1 - l * t - d (l * t)) / l)
        = -k / l * (exp (l * t) - 1 - l * t - d (l * t)) := by field_simp; ring
    rw [e2, e3]
    nlinarith

/-- Lemma 7 of the paper, for finitely many values and `l² ≤ 2`. -/
lemma exp_moment (s : Finset ℕ) (q k : ℕ → ℝ) {l : ℝ} (hq : ∀ x ∈ s, 0 ≤ q x) (h0 : ∑ x ∈ s, q x = 1)
    (h1 : ∑ x ∈ s, q x * k x = 0) (h2 : ∑ x ∈ s, q x * k x ^ 2 = 1) (hl : 0 < l) (hl2 : l ^ 2 ≤ 2)
    (hk : ∀ x ∈ s, -l ≤ k x) (hE : l * ∑ x ∈ s, q x * |k x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x ∈ s, q x * exp (-t * k x) ≤ exp (t ^ 2 / 2) := by
  refine le_trans ?_ (cosh_bound hl hl2 ht)
  have hy : 0 ≤ l * t := by positivity
  set A := exp (l * t) - 1 - l * t with hA
  set B := exp (-(l * t)) - 1 + l * t with hB
  set D := d (l * t) with hD
  set E := ∑ x ∈ s, q x * |k x| with hEdef
  have hsum : ∑ x ∈ s, q x * exp (-t * k x) ≤ ∑ x ∈ s, (q x - t * (q x * k x) + q x * k x ^ 2 * (D / l ^ 2)
      + (q x * |k x| - q x * k x) * ((A - D) / l / 2) + (q x * |k x| + q x * k x) * ((B - D) / l / 2)) := by
    refine sum_le_sum fun x hx => ?_
    refine (mul_le_mul_of_nonneg_left (pointwise hl ht (hk x hx)) (hq x hx)).trans (le_of_eq ?_)
    ring
  refine hsum.trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_mul, ← sum_mul,
    sum_sub_distrib, sum_add_distrib, h0, h1, h2, ← hEdef]
  have hc : cosh (l * t) - 1 = (A + B) / 2 := by rw [cosh_eq, hA, hB]; ring
  have hpos : 0 ≤ A + B - 2 * D := by
    have e : A + B = 2 * (cosh (l * t) - 1) := by rw [hc]; ring
    have := cosh_ge hy
    have := d_le hy
    linarith
  rw [hc]
  have h3 : l * E * (A + B - 2 * D) ≤ A + B - 2 * D := by nlinarith
  have e : 1 - t * 0 + 1 * (D / l ^ 2) + (E - 0) * ((A - D) / l / 2) + (E + 0) * ((B - D) / l / 2)
      = 1 + (2 * D + l * E * (A + B - 2 * D)) / (2 * l ^ 2) := by field_simp; ring
  rw [e]
  have : (A + B) / 2 / l ^ 2 = (A + B) / (2 * l ^ 2) := by field_simp
  rw [this]
  have h4 : 2 * D + l * E * (A + B - 2 * D) ≤ A + B := by linarith
  have := div_le_div_of_nonneg_right h4 (by positivity : 0 ≤ 2 * l ^ 2)
  linarith

/-- An exponential moment bound gives a lower bound for the divergence. -/
lemma divergence_ge (s : Finset ℕ) (P q k : ℕ → ℝ) (hP : IsProb s P) (hq : ∀ x ∈ s, 0 < q x)
    (hexp : ∀ t : ℝ, 0 ≤ t → ∑ x ∈ s, q x * exp (-t * k x) ≤ exp (t ^ 2 / 2))
    (hμ : ∑ x ∈ s, P x * k x ≤ 0) : (∑ x ∈ s, P x * k x) ^ 2 / 2 ≤ divergence s P q := by
  obtain ⟨hP0, hP1⟩ := hP
  set μ := ∑ x ∈ s, P x * k x with hμdef
  have h := hexp (-μ) (by linarith)
  have hR : ∑ x ∈ s, q x * exp (μ * k x) * exp (-(μ ^ 2 / 2)) ≤ 1 := by
    rw [← sum_mul]
    have : ∑ x ∈ s, q x * exp (μ * k x) ≤ exp (μ ^ 2 / 2) := by simpa using h
    calc _ ≤ exp (μ ^ 2 / 2) * exp (-(μ ^ 2 / 2)) := by gcongr
      _ = 1 := by rw [← exp_add]; simp
  have hpt : ∀ x ∈ s, P x - q x * exp (μ * k x) * exp (-(μ ^ 2 / 2)) + μ * (P x * k x) - P x * (μ ^ 2 / 2)
      ≤ P x * log (P x / q x) := by
    intro x hx
    have hqx := hq x hx
    rcases (hP0 x hx).eq_or_lt with h0 | h0
    · rw [← h0]
      have : 0 < q x * exp (μ * k x) * exp (-(μ ^ 2 / 2)) := by positivity
      simp; linarith
    · set R := q x * exp (μ * k x) * exp (-(μ ^ 2 / 2)) with hRdef
      have hR0 : 0 < R := by positivity
      have h1 := log_le_sub_one_of_pos (div_pos hR0 h0)
      have h2 : log (R / P x) = μ * k x - μ ^ 2 / 2 - log (P x / q x) := by
        rw [log_div hR0.ne' h0.ne', hRdef, log_mul (by positivity) (by positivity), log_mul hqx.ne' (by positivity),
          log_exp, log_exp, log_div h0.ne' hqx.ne']
        ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 h0.le
      have h4 : P x * (R / P x - 1) = R - P x := by field_simp
      rw [h4] at h3
      linarith
  have := sum_le_sum hpt
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_mul, hP1, ← hμdef] at this
  rw [← sum_mul] at hR
  unfold divergence
  nlinarith

/-! ## 4. Moments of the binomial law -/

lemma binWeight_pos {n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {x : ℕ} (hx : x ∈ range (n + 1)) : 0 < binWeight n p x := by
  have h1 : 0 < 1 - p := by linarith
  have : 0 < n.choose x := Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hx)
  unfold binWeight; positivity

lemma sum_binWeight (n : ℕ) (p : ℝ) : ∑ x ∈ range (n + 1), binWeight n p x = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact sum_congr rfl fun x _ => by unfold binWeight; ring

/-- `E x g(x) = n p E' g(x+1)`, where `E'` belongs to `n - 1`. -/
lemma sum_mul_id (n : ℕ) (p : ℝ) (g : ℝ → ℝ) :
    ∑ x ∈ range (n + 2), binWeight (n + 1) p x * (x * g x)
      = (n + 1) * p * ∑ x ∈ range (n + 1), binWeight n p x * g (x + 1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun x _ => ?_
  have h : ((n + 1 : ℕ) : ℝ) * n.choose x = (n + 1).choose (x + 1) * (x + 1 : ℕ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n x
  unfold binWeight
  rw [Nat.add_sub_add_right, pow_succ]
  push_cast at h ⊢
  linear_combination (-(p ^ x * p * (1 - p) ^ (n - x) * g (x + 1))) * h

lemma m1 (n : ℕ) (p : ℝ) : ∑ x ∈ range (n + 1), binWeight n p x * (x : ℝ) = n * p := by
  cases n with
  | zero => simp
  | succ n =>
    have := sum_mul_id n p (fun _ => 1)
    simp only [mul_one, sum_binWeight] at this
    rw [this]; push_cast; ring

lemma m2 (n : ℕ) (p : ℝ) : ∑ x ∈ range (n + 1), binWeight n p x * ((x : ℝ) * (x - 1)) = n * (n - 1) * p ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have := sum_mul_id n p (fun x => x - 1)
    simp only [add_sub_cancel_right, m1] at this
    rw [this]; push_cast; ring

lemma m3 (n : ℕ) (p : ℝ) :
    ∑ x ∈ range (n + 1), binWeight n p x * ((x : ℝ) * ((x - 1) * (x - 2))) = n * (n - 1) * (n - 2) * p ^ 3 := by
  cases n with
  | zero => simp
  | succ n =>
    have := sum_mul_id n p (fun x => (x - 1) * (x - 2))
    have e : ∀ x : ℕ, ((x : ℝ) + 1 - 1) * ((x : ℝ) + 1 - 2) = x * (x - 1) := fun x => by ring
    simp only [e, m2] at this
    rw [this]; push_cast; ring

lemma m4 (n : ℕ) (p : ℝ) : ∑ x ∈ range (n + 1), binWeight n p x * ((x : ℝ) * ((x - 1) * ((x - 2) * (x - 3))))
    = n * (n - 1) * (n - 2) * (n - 3) * p ^ 4 := by
  cases n with
  | zero => simp
  | succ n =>
    have := sum_mul_id n p (fun x => (x - 1) * ((x - 2) * (x - 3)))
    have e : ∀ x : ℕ, ((x : ℝ) + 1 - 1) * (((x : ℝ) + 1 - 2) * ((x : ℝ) + 1 - 3)) = x * ((x - 1) * (x - 2)) :=
      fun x => by ring
    simp only [e, m3] at this
    rw [this]; push_cast; ring

/-- The mean of a polynomial of degree at most `4`. -/
lemma mean_poly (n : ℕ) (p a b c e f : ℝ) (g : ℝ → ℝ)
    (hg : ∀ x : ℝ, g x = a + b * x + c * (x * (x - 1)) + e * (x * ((x - 1) * (x - 2)))
      + f * (x * ((x - 1) * ((x - 2) * (x - 3))))) :
    mean (range (n + 1)) (binWeight n p) g = a + b * (n * p) + c * (n * (n - 1) * p ^ 2)
      + e * (n * (n - 1) * (n - 2) * p ^ 3) + f * (n * (n - 1) * (n - 2) * (n - 3) * p ^ 4) := by
  unfold mean
  rw [← m1, ← m2, ← m3, ← m4]
  have h0 := sum_binWeight n p
  have : a = a * ∑ x ∈ range (n + 1), binWeight n p x := by rw [h0, mul_one]
  conv_rhs => rw [this]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [hg]; ring

/-- `T = 2 e₂`, so that `K = T / √(2n(n-1))`. -/
noncomputable def T (n : ℕ) (p x : ℝ) : ℝ :=
  ((x - n * p) ^ 2 - (1 - 2 * p) * (x - n * p) - n * p * (1 - p)) / (p * (1 - p))

lemma K_eq (n : ℕ) (p x : ℝ) : K n p x = T n p x / √(2 * n * (n - 1)) := by
  unfold K T; rw [div_div]

lemma R_sq {n : ℕ} (hn : 2 ≤ n) : √(2 * n * (n - 1) : ℝ) ^ 2 = 2 * n * (n - 1) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact sq_sqrt (by nlinarith)

lemma R_pos {n : ℕ} (hn : 2 ≤ n) : 0 < √(2 * n * (n - 1) : ℝ) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact sqrt_pos.2 (by nlinarith)

/-- `K` has degree 2 and positive leading coefficient, is orthogonal to `1` and to `x`, and has norm `1`. -/
theorem kravchuk_normalised {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    mean (range (n + 1)) (binWeight n p) (K n p) = 0
    ∧ mean (range (n + 1)) (binWeight n p) (fun x => K n p x * x) = 0
    ∧ mean (range (n + 1)) (binWeight n p) (fun x => K n p x ^ 2) = 1 := by
  have hq : 1 - p ≠ 0 := by linarith
  have hp0 := hp.ne'
  have hR := (R_pos hn).ne'
  have hR2 := R_sq hn
  set R := √(2 * n * (n - 1) : ℝ) with hRdef
  have hK : ∀ x, K n p x = ((x - n * p) ^ 2 - (1 - 2 * p) * (x - n * p) - n * p * (1 - p)) / (p * (1 - p) * R) :=
    fun x => rfl
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · rw [mean_poly n p (n * (n - 1) * p ^ 2 / (p * (1 - p) * R)) (-(2 * (n - 1) * p) / (p * (1 - p) * R))
      (1 / (p * (1 - p) * R)) 0 0 _ (fun x => by rw [hK]; field_simp; ring)]
    field_simp; ring
  · rw [mean_poly n p 0 ((n * (n - 1) * p ^ 2 - 2 * (n - 1) * p) / (p * (1 - p) * R))
      ((2 - 2 * (n - 1) * p) / (p * (1 - p) * R)) (1 / (p * (1 - p) * R)) 0 _
      (fun x => by rw [hK]; field_simp; ring)]
    field_simp; ring
  · have hc : (p * (1 - p) * R) ^ 2 = p ^ 2 * (1 - p) ^ 2 * (2 * n * (n - 1)) := by rw [mul_pow, mul_pow, hR2]
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    -- with b = 2(n-1)p, c = n(n-1)p² : (x(x-1) - b x + c)²
    rw [mean_poly n p ((n * (n - 1) * p ^ 2) ^ 2 / (p ^ 2 * (1 - p) ^ 2 * (2 * n * (n - 1))))
      (((2 * (n - 1) * p) ^ 2 - 2 * (2 * (n - 1) * p) * (n * (n - 1) * p ^ 2)) / (p ^ 2 * (1 - p) ^ 2 * (2 * n * (n - 1))))
      ((2 + (2 * (n - 1) * p) ^ 2 + 2 * (n * (n - 1) * p ^ 2) - 4 * (2 * (n - 1) * p)) / (p ^ 2 * (1 - p) ^ 2 * (2 * n * (n - 1))))
      ((4 - 2 * (2 * (n - 1) * p)) / (p ^ 2 * (1 - p) ^ 2 * (2 * n * (n - 1))))
      (1 / (p ^ 2 * (1 - p) ^ 2 * (2 * n * (n - 1)))) _
      (fun x => by rw [hK, div_pow, hc]; field_simp; ring)]
    field_simp; ring

/-! ## 5. The binomial law satisfies the conditions of the lemma -/

/-- Formula (7) of the paper: `T(x) = x(x-1)/h - 2xy + y(y-1)h` with `h = p/(1-p)`, `y = n - x`. -/
lemma T_eq {n : ℕ} {p x : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    T n p x = x * (x - 1) * ((1 - p) / p) - 2 * x * (n - x) + (n - x) * (n - x - 1) * (p / (1 - p)) := by
  have hq : 1 - p ≠ 0 := by linarith
  have := hp.ne'
  unfold T; field_simp; ring

/-- Step 1: for `p ≤ 1/2` only `x = 1` can give `K(x) < -1`. -/
lemma step1 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) {x : ℕ} (hx : x ≤ n) (hx1 : x ≠ 1 ∨ n = 2) :
    -√(2 * n * (n - 1) : ℝ) ≤ T n p x := by
  have hp1 : p < 1 := by linarith
  have hq : 0 < 1 - p := by linarith
  have hR2 := R_sq hn
  have hR0 := R_pos hn
  set R := √(2 * n * (n - 1) : ℝ) with hRdef
  rw [T_eq hp hp1]
  have h0 : 0 < p / (1 - p) := by positivity
  have h1 : 0 < (1 - p) / p := by positivity
  have hprod : p / (1 - p) * ((1 - p) / p) = 1 := by field_simp
  have h2 : 1 ≤ (1 - p) / p := by rw [le_div_iff₀ hp]; linarith
  set h := p / (1 - p)
  set g := (1 - p) / p
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
  push_cast at *
  have ey : (x : ℝ) + y - x = y := by ring
  rw [ey]
  rcases Nat.lt_or_ge x 2 with h3 | h3
  · interval_cases x
    · have : 0 ≤ (y : ℝ) * (y - 1) := by
        rcases Nat.eq_zero_or_pos y with rfl | hy
        · simp
        · have : (1 : ℝ) ≤ y := by exact_mod_cast hy
          nlinarith
      have := mul_nonneg this h0.le
      simp only [Nat.cast_zero]
      nlinarith
    · have hy : y = 1 := by omega
      subst hy
      norm_num at hR2 ⊢
      nlinarith
  · have hx' : (2 : ℝ) ≤ x := by exact_mod_cast h3
    rcases Nat.lt_or_ge y 2 with h4 | h4
    · interval_cases y
      · norm_num
        have : 0 ≤ (x : ℝ) * (x - 1) * g := by have : (0 : ℝ) ≤ x - 1 := by linarith
                                               positivity
        linarith
      · norm_num at hR2 ⊢
        have h5 : (x : ℝ) * (x - 1) ≤ x * (x - 1) * g := by
          have : 0 ≤ (x : ℝ) * (x - 1) := by nlinarith
          nlinarith
        have h6 : x ≤ R := by nlinarith
        nlinarith
    · have hy' : (2 : ℝ) ≤ y := by exact_mod_cast h4
      have hn4 : (4 : ℝ) ≤ x + y := by linarith
      have hxy : 2 * ((x : ℝ) + y - 2) ≤ x * y := by nlinarith
      have hR : 1.4 * ((x : ℝ) + y) - 0.75 ≤ R := by
        apply le_of_sq_le_sq _ hR0.le
        rw [hR2]; nlinarith
      have hG : ((x : ℝ) + y) * (x + y - 1) / 2 ≤ x * y * (R - (x + y - 1)) := by
        have h7 : 0.4 * ((x : ℝ) + y) + 0.25 ≤ R - (x + y - 1) := by linarith
        calc ((x : ℝ) + y) * (x + y - 1) / 2 ≤ 2 * ((x : ℝ) + y - 2) * (0.4 * ((x : ℝ) + y) + 0.25) := by nlinarith
          _ ≤ x * y * (R - (x + y - 1)) := by
            apply mul_le_mul hxy h7 (by linarith) (by positivity)
      set a := (x : ℝ) * (x - 1) * g with ha
      set b := (y : ℝ) * (y - 1) * h with hb
      have ha0 : 0 ≤ a := by have : (0 : ℝ) ≤ x - 1 := by linarith
                             positivity
      have hb0 : 0 ≤ b := by have : (0 : ℝ) ≤ y - 1 := by linarith
                             positivity
      have hab : a * b = x * y * (x * y - (x + y - 1)) := by
        have : a * b = x * (x - 1) * (y * (y - 1)) * (h * g) := by rw [ha, hb]; ring
        rw [this, hprod]; ring
      have : 2 * (x : ℝ) * y - R ≤ a + b := by
        apply le_of_sq_le_sq _ (by linarith)
        nlinarith [sq_nonneg (a - b)]
      linarith

/-- The conditions of the lemma. -/
def Good (n : ℕ) (p : ℝ) : Prop := ∃ l : ℝ, 0 < l ∧ l ^ 2 ≤ 2 ∧ (∀ x ∈ range (n + 1), -l ≤ K n p x)
  ∧ l * ∑ x ∈ range (n + 1), binWeight n p x * |K n p x| ≤ 1

set_option maxHeartbeats 1000000 in
lemma good_half {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) : Good n p := by
  have hp1 : p < 1 := by linarith
  have hq : 0 < 1 - p := by linarith
  have hR2 := R_sq hn
  have hR0 := R_pos hn
  obtain ⟨M0, -, M2⟩ := kravchuk_normalised hn hp hp1
  unfold mean at M0 M2
  have hw : ∀ x ∈ range (n + 1), 0 < binWeight n p x := fun x hx => binWeight_pos hp hp1 hx
  by_cases hbig : ∀ x ∈ range (n + 1), -1 ≤ K n p x
  · refine ⟨1, one_pos, by norm_num, hbig, ?_⟩
    have : ∑ x ∈ range (n + 1), binWeight n p x * |K n p x|
        ≤ ∑ x ∈ range (n + 1), (binWeight n p x + binWeight n p x * K n p x ^ 2) / 2 := by
      refine sum_le_sum fun x hx => ?_
      have h1 := hw x hx
      have h2 : |K n p x| ≤ (1 + K n p x ^ 2) / 2 := by
        rw [← sq_abs (K n p x)]; nlinarith [sq_nonneg (|K n p x| - 1)]
      nlinarith
    rw [← sum_div, sum_add_distrib, sum_binWeight, M2] at this
    linarith
  · push Not at hbig
    obtain ⟨x0, hx0, hlt⟩ := hbig
    have hx0n : x0 ≤ n := by simpa [Nat.lt_succ_iff] using hx0
    set R := √(2 * n * (n - 1) : ℝ) with hRdef
    have hKT : ∀ x, K n p x = T n p x / R := K_eq n p
    have hTlt : T n p x0 < -R := by
      rw [hKT, div_lt_iff₀ hR0] at hlt; linarith
    have hx1 : x0 = 1 ∧ n ≠ 2 := by
      by_contra hcon
      have := step1 hn hp hp2 hx0n (by tauto)
      linarith
    obtain ⟨rfl, hn2⟩ := hx1
    have hn3 : 3 ≤ n := by omega
    have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    rw [T_eq hp hp1] at hTlt
    set h := p / (1 - p) with hh
    have h0 : 0 < h := by positivity
    have hph : p ≤ h := by rw [hh, le_div_iff₀ hq]; nlinarith
    set u := ((n : ℝ) - 2) * h with hu
    have hu0 : 0 < u := by have : (0 : ℝ) < n - 2 := by linarith
                           positivity
    have hT1 : T n p 1 = -((n - 1) * (2 - u)) := by rw [T_eq hp hp1, hu]; ring
    have hc1 : R < (n - 1) * (2 - u) := by
      push_cast at hTlt
      have : (1 : ℝ) * (1 - 1) * ((1 - p) / p) - 2 * 1 * (n - 1) + (n - 1) * (n - 1 - 1) * h
        = -((n - 1) * (2 - u)) := by rw [hu]; ring
      linarith
    have hu2 : 0 < 2 - u := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hc2 : 2 * (n : ℝ) < (n - 1) * (2 - u) ^ 2 := by
      have h1 : R ^ 2 < ((n - 1) * (2 - u)) ^ 2 := pow_lt_pow_left₀ hc1 hR0.le (by norm_num)
      rw [hR2] at h1
      have h2 : (0 : ℝ) < n - 1 := by linarith
      by_contra hneg
      push Not at hneg
      nlinarith
    have hu1 : u < 1 := by nlinarith
    -- step 2
    have hT2 : 0 ≤ T n p 2 := by
      have e : T n p 2 = (2 - 4 * u + (n - 3) * h * u) / h := by
        rw [T_eq hp hp1, hu]
        have : (1 - p) / p = 1 / h := by rw [hh]; field_simp
        rw [this, ← hh]; field_simp; ring
      rw [e]
      apply div_nonneg _ h0.le
      have e2 : (n - 3) * h * u = u ^ 2 - h * u := by rw [hu]; ring
      rw [e2]
      have h3 : h * ((n : ℝ) - 2) * u ≤ 1 := by
        have : h * ((n : ℝ) - 2) = u := by rw [hu]; ring
        rw [this]; nlinarith
      have h4 : h * u * (n - 1) ≤ 2 := by
        have : (0 : ℝ) < h * u := by positivity
        nlinarith
      have h5 : 0 ≤ (n - 1) * (2 - 4 * u + (u ^ 2 - h * u)) := by nlinarith
      exact nonneg_of_mul_nonneg_right h5 (by linarith)
    have hTpos : ∀ x : ℕ, x ≠ 1 → x ≤ n → 0 ≤ T n p x := by
      intro x hx hxn
      rcases Nat.lt_or_ge x 2 with h3 | h3
      · have : x = 0 := by omega
        subst this
        rw [T_eq hp hp1]
        have : (0 : ℝ) ≤ n * (n - 1) * h := by have : (0 : ℝ) ≤ n - 1 := by linarith
                                               positivity
        push_cast
        nlinarith
      · have hx' : (2 : ℝ) ≤ x := by exact_mod_cast h3
        have e : T n p x = (x - 1) * T n p 2 + (x - 2) * (-T n p 1) + (x - 1) * (x - 2) / (p * (1 - p)) := by
          unfold T; field_simp; ring
        have h4 : 0 ≤ -T n p 1 := by rw [hT1]; nlinarith
        have h5 : (0 : ℝ) ≤ x - 1 := by linarith
        have h6 : (0 : ℝ) ≤ x - 2 := by linarith
        rw [e]; positivity
    -- step 3
    set l := (n - 1) * (2 - u) / R with hl
    have hn1 : (0 : ℝ) < n - 1 := by linarith
    have hl0 : 0 < l := by positivity
    have hK1 : K n p 1 = -l := by rw [hKT, hT1, hl]; ring
    have hl2 : l ^ 2 = (n - 1) * (2 - u) ^ 2 / (2 * n) := by
      rw [hl, div_pow, hR2]; field_simp
    have hKpos : ∀ x : ℕ, x ≠ 1 → x ≤ n → 0 ≤ K n p x := fun x hx hxn => by
      rw [hKT]; exact div_nonneg (hTpos x hx hxn) hR0.le
    refine ⟨l, hl0, ?_, ?_, ?_⟩
    · rw [hl2, div_le_iff₀ (by positivity)]
      have : (2 - u) ^ 2 ≤ 4 := by nlinarith
      nlinarith
    · intro x hx
      by_cases hx1 : x = 1
      · subst hx1; push_cast; rw [hK1]
      · have := hKpos x hx1 (by simpa [Nat.lt_succ_iff] using hx)
        linarith
    · have hmem : 1 ∈ range (n + 1) := by simp; omega
      have e : ∑ x ∈ range (n + 1), binWeight n p x * |K n p x|
          = ∑ x ∈ range (n + 1), (binWeight n p x * K n p x + if x = 1 then 2 * l * binWeight n p 1 else 0) := by
        refine sum_congr rfl fun x hx => ?_
        by_cases hx1 : x = 1
        · subst hx1
          simp only [if_true]
          push_cast
          rw [hK1, abs_neg, abs_of_pos hl0]; ring
        · rw [if_neg hx1, abs_of_nonneg (hKpos x hx1 (by simpa [Nat.lt_succ_iff] using hx)), add_zero]
      rw [e, sum_add_distrib, M0, sum_ite_eq' _ _ _, if_pos hmem, zero_add]
      have hw1 : binWeight n p 1 = n * p * (1 - p) ^ (n - 1) := by unfold binWeight; simp
      have e2 : l * (2 * l * binWeight n p 1) = (n - 1) * p * ((2 - u) ^ 2 * (1 - p) ^ (n - 1)) := by
        have : l * (2 * l * binWeight n p 1) = 2 * l ^ 2 * binWeight n p 1 := by ring
        rw [this, hl2, hw1]; field_simp
      rw [e2]
      have b1 : (1 - p) ^ (n - 1) ≤ exp (-((n - 1) * p)) := by
        calc (1 - p) ^ (n - 1) ≤ exp (-p) ^ (n - 1) :=
              pow_le_pow_left₀ hq.le (by have := add_one_le_exp (-p); linarith) _
          _ = exp (-((n - 1) * p)) := by
            rw [← exp_nat_mul, Nat.cast_sub (by omega)]; push_cast; ring_nf
      have b2 : (2 - u) ^ 2 ≤ 4 * exp (-((n - 2) * p)) := by
        have h1 : 2 - u ≤ 2 * exp (-((n - 2) * p / 2)) := by
          have h2 := add_one_le_exp (-((n - 2) * p / 2))
          have h3 : ((n : ℝ) - 2) * p ≤ u := by rw [hu]; exact mul_le_mul_of_nonneg_left hph (by linarith)
          linarith
        calc (2 - u) ^ 2 ≤ (2 * exp (-((n - 2) * p / 2))) ^ 2 := pow_le_pow_left₀ hu2.le h1 2
          _ = 4 * exp (-((n - 2) * p)) := by
            rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf
      set z := (2 * (n : ℝ) - 3) * p with hz
      have b3 : (2 - u) ^ 2 * (1 - p) ^ (n - 1) ≤ 4 * exp (-z) := by
        calc _ ≤ 4 * exp (-((n - 2) * p)) * exp (-((n - 1) * p)) :=
              mul_le_mul b2 b1 (by positivity) (by positivity)
          _ = 4 * exp (-z) := by rw [mul_assoc, ← exp_add, hz]; ring_nf
      have b4 : z * exp (-z) ≤ exp (-1) := by
        have h1 := add_one_le_exp (z - 1)
        have h2 : exp (-1) = exp (z - 1) * exp (-z) := by rw [← exp_add]; ring_nf
        rw [h2]
        exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      have b5 : exp (-1) ≤ 3 / 8 := by
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        have := exp_one_gt_d9
        norm_num at this ⊢; linarith
      have b6 : ((n : ℝ) - 1) * p ≤ 2 / 3 * z := by rw [hz]; nlinarith
      calc (n - 1) * p * ((2 - u) ^ 2 * (1 - p) ^ (n - 1)) ≤ 2 / 3 * z * (4 * exp (-z)) := by
            apply mul_le_mul b6 b3 (by positivity)
            have : 0 ≤ (n - 1) * p := by positivity
            linarith
        _ ≤ 1 := by nlinarith

/-- The map `x ↦ n - x` exchanges `p` and `1 - p`. -/
lemma K_symm {n : ℕ} (p x : ℝ) : K n (1 - p) (n - x) = K n p x := by
  unfold K; congr 1 <;> ring

lemma good {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : Good n p := by
  rcases le_total p (1 / 2) with h | h
  · exact good_half hn hp h
  · obtain ⟨l, h0, h1, h2, h3⟩ := good_half hn (p := 1 - p) (by linarith) (by linarith)
    have hK : ∀ x ∈ range (n + 1), K n p x = K n (1 - p) ((n - x : ℕ) : ℝ) := by
      intro x hx
      rw [Nat.cast_sub (by simpa [Nat.lt_succ_iff] using hx), K_symm]
    refine ⟨l, h0, h1, fun x hx => ?_, ?_⟩
    · rw [hK x hx]; exact h2 _ (by simp)
    · refine le_trans (le_of_eq ?_) h3
      congr 1
      rw [← sum_range_reflect (fun x => binWeight n (1 - p) x * |K n (1 - p) x|)]
      refine sum_congr rfl fun x hx => ?_
      have hxn : x ≤ n := by simpa [Nat.lt_succ_iff] using hx
      have e : n + 1 - 1 - x = n - x := by omega
      rw [e, hK x hx]
      congr 1
      unfold binWeight
      rw [Nat.choose_symm hxn, Nat.sub_sub_self hxn]; ring

/-! ## 6. The theorem -/

/-- **Conjecture 3.4 of P. Harremoës and F. Matúš.** For all `n ≥ 2`, `0 < p < 1` and every probability vector `P` on
`{0, ..., n}` with `E_P K ≤ 0` we have `(E_P K)² / 2 ≤ D(P ‖ bin(n,p))`. -/
theorem binomial_divergence {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (P : ℕ → ℝ)
    (hP : IsProb (range (n + 1)) P) (hμ : mean (range (n + 1)) P (K n p) ≤ 0) :
    mean (range (n + 1)) P (K n p) ^ 2 / 2 ≤ divergence (range (n + 1)) P (binWeight n p) := by
  obtain ⟨M0, -, M2⟩ := kravchuk_normalised hn hp hp1
  obtain ⟨l, h0, h1, h2, h3⟩ := good hn hp hp1
  exact divergence_ge _ P _ (fun x => K n p x) hP (fun x hx => binWeight_pos hp hp1 hx)
    (fun t ht => exp_moment _ _ (fun x => K n p x) (fun x hx => (binWeight_pos hp hp1 hx).le) (sum_binWeight n p)
      M0 M2 h0 h1 h2 h3 ht) hμ

/-! ## 7. The Poisson conjecture is false for order 3 -/

/-- The weight of `x` under the Poisson law. -/
noncomputable def poissonWeight (lam : ℝ) (x : ℕ) : ℝ := exp (-lam) * lam ^ x / x.factorial

/-- The normalised Charlier polynomial of order `k`; `∏ (x - j)` over `j < i` is the falling factorial. -/
noncomputable def charlier (k : ℕ) (lam x : ℝ) : ℝ :=
  (√(lam ^ k * k.factorial))⁻¹ * ∑ i ∈ range (k + 1), k.choose i * (-lam) ^ (k - i) * ∏ j ∈ range i, (x - j)

/-- Conjecture 17 of P. Harremoës, O. Johnson and I. Kontoyiannis for one `k` and one `λ`, restricted to random variables
with finitely many values. (So the negation is stronger than the negation for all random variables.) -/
def PoissonConjecture (k : ℕ) (lam : ℝ) : Prop :=
  ∀ (s : Finset ℕ) (P : ℕ → ℝ), IsProb s P → mean s P (charlier k lam) ≤ 0 →
    mean s P (charlier k lam) ^ 2 / 2 ≤ divergence s P (poissonWeight lam)

/-- The constant `X = 2` is a counterexample for `k = 3` and `λ = 1/10`. -/
theorem poisson_conjecture_false : ¬ PoissonConjecture 3 (1 / 10) := by
  intro H
  have hprob : IsProb {2} (fun _ => 1) := ⟨fun _ _ => zero_le_one, by simp⟩
  have hsum : ∑ i ∈ range (3 + 1), ((3 : ℕ).choose i : ℝ) * (-(1 / 10)) ^ (3 - i) * ∏ j ∈ range i, ((2 : ℕ) - (j : ℝ))
      = -(541 / 1000) := by
    simp [sum_range_succ, prod_range_succ, Nat.choose]; norm_num
  have hC : charlier 3 (1 / 10) ((2 : ℕ) : ℝ) = -((√((1 / 10) ^ 3 * (Nat.factorial 3 : ℕ)))⁻¹ * (541 / 1000)) := by
    unfold charlier; rw [hsum]; ring
  have hsq : charlier 3 (1 / 10) ((2 : ℕ) : ℝ) ^ 2 = 292681 / 6000 := by
    rw [hC, neg_sq, mul_pow, inv_pow, sq_sqrt (by positivity)]
    norm_num [Nat.factorial]
  have h := H {2} (fun _ => 1) hprob (by
    simp only [mean, sum_singleton, one_mul]
    rw [hC]
    have : 0 ≤ (√((1 / 10 : ℝ) ^ 3 * (Nat.factorial 3 : ℕ)))⁻¹ * (541 / 1000) := by positivity
    linarith)
  simp only [mean, divergence, sum_singleton, one_mul] at h
  rw [hsq] at h
  have hlog : log (1 / poissonWeight (1 / 10) 2) = 1 / 10 + log 200 := by
    have : 1 / poissonWeight (1 / 10) 2 = exp (1 / 10) * 200 := by
      unfold poissonWeight
      rw [exp_neg]; field_simp; norm_num [Nat.factorial]
    rw [this, log_mul (exp_pos _).ne' (by norm_num), log_exp]
  rw [hlog] at h
  have h200 : log 200 ≤ 8 * log 2 := by
    have : (8 : ℝ) * log 2 = log (2 ^ 8) := by rw [log_pow]; norm_num
    rw [this]; exact log_le_log (by norm_num) (by norm_num)
  have := log_two_lt_d9
  norm_num at h
  linarith

end BinomialDivergence

#print axioms BinomialDivergence.binomial_divergence
#print axioms BinomialDivergence.kravchuk_normalised
#print axioms BinomialDivergence.poisson_conjecture_false
