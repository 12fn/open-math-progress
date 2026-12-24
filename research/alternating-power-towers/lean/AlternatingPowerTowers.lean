import Mathlib

/-!
# Alternating power towers

Let `1 < a < b`, `a_1 = a`, `b_1 = b`, `a_{n+1} = a ^ b_n`, `b_{n+1} = b ^ a_n`. S. Manyama (2011)
conjectured: for even `n` the value of `b` at which the order of `a_n` and `b_n` changes tends to
`a` for `n → ∞`, for every `a > 1` (Conjecture 3.2).

Every `a` with `1 < a < e^(1/e)` is `base u = exp (u e^(-1/u))` for exactly one `u` in `(0, 1)`
(`existsUnique_base`). Put `boundary u = exp (e^(-u) / u)`. This is larger than `base u`.

* `even_lt`: if `a = base u` and `a < b ≤ boundary u`, then `a_n < b_n` for every even `n ≥ 2`.
* `even_reversed`: if `a = base u` and `b > boundary u`, then `a_n > b_n` for all large even `n`.
* `even_reversed_of_large`: if `a ≥ e^(1/e)` and `b > a`, then `a_n > b_n` for all large even `n`.
* `tendsto_firstReversal`, `tendsto_firstReversal_of_large`, `tendsto_threshold`,
  `tendsto_threshold_of_large`: the limit is `boundary u` in the first case and `a` in the second.
* `example_lt`: for `a = 1.1`, `b = 2` always `a_n < b_n`.
* `conjecture_false`: the conjecture is false.
* `ratios`: Theorem 2.1 of the source.
-/

open Real Filter Topology Set
noncomputable section
namespace AlternatingPowerTowers

/-- The pair `(a_n, b_n)`. Index 0 is `(1, 1)`, so `a_1 = a`, `b_1 = b`, and
`a_{n+1} = a ^ b_n`, `b_{n+1} = b ^ a_n`. -/
def pair (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 => (a ^ (pair a b n).2, b ^ (pair a b n).1)

/-- `a_n = a ^ (b ^ (a ^ …))`, with `n` letters. -/
def A (a b : ℝ) (n : ℕ) : ℝ := (pair a b n).1
/-- `b_n = b ^ (a ^ (b ^ …))`, with `n` letters. -/
def B (a b : ℝ) (n : ℕ) : ℝ := (pair a b n).2

variable {a b : ℝ}

@[simp] lemma A_zero : A a b 0 = 1 := rfl
@[simp] lemma B_zero : B a b 0 = 1 := rfl
lemma A_succ (n : ℕ) : A a b (n + 1) = a ^ B a b n := rfl
lemma B_succ (n : ℕ) : B a b (n + 1) = b ^ A a b n := rfl
@[simp] lemma A_one : A a b 1 = a := by simp [A_succ]
@[simp] lemma B_one : B a b 1 = b := by simp [B_succ]

/-! ## The slopes of the logarithm -/

/-- `log x / (x - 1)` decreases. -/
lemma slope_log {s t : ℝ} (hs : 1 < s) (hst : s < t) : log t * (s - 1) < log s * (t - 1) := by
  have h := strictConcaveOn_log_Ioi.slope_anti_adjacent (x := 1) (y := s) (z := t)
    (by simp) (by simp; linarith) hs hst
  rw [log_one, sub_zero, div_lt_div_iff₀ (by linarith) (by linarith)] at h
  nlinarith

/-- `x log x / (x - 1)` increases. -/
lemma slope_mul_log {s t : ℝ} (hs : 1 < s) (hst : s < t) :
    s * log s * (t - 1) < t * log t * (s - 1) := by
  have h := strictConvexOn_mul_log.slope_strict_mono_adjacent (x := 1) (y := s) (z := t)
    (by simp) (by simp; linarith) hs hst
  rw [log_one, mul_zero, sub_zero, div_lt_div_iff₀ (by linarith) (by linarith)] at h
  nlinarith

/-- One step to an even index. -/
lemma step_even (ha : 1 < a) (hb : 1 < b) {x0 y0 x1 y1 x2 y2 : ℝ}
    (hx : x0 < x1) (hy : y0 < y1) (e1 : x1 = a ^ y0) (e2 : y1 = b ^ x0) (e3 : x2 = a ^ y1)
    (e4 : y2 = b ^ x1) (h10 : y1 * x0 ≤ y0 * x1) (h12 : y1 * x2 < y2 * x1) :
    b ^ x2 * x2 < y2 * a ^ y2 := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have la := log_pos ha
  have lb := log_pos hb
  have lx1 : log x1 = y0 * log a := by rw [e1, log_rpow a0]
  have ly1 : log y1 = x0 * log b := by rw [e2, log_rpow b0]
  have x1p : 0 < x1 := e1 ▸ rpow_pos_of_pos a0 _
  have y1p : 0 < y1 := e2 ▸ rpow_pos_of_pos b0 _
  have x2p : 0 < x2 := e3 ▸ rpow_pos_of_pos a0 _
  have y2p : 0 < y2 := e4 ▸ rpow_pos_of_pos b0 _
  have hx12 : x1 < x2 := by rw [e1, e3]; exact rpow_lt_rpow_of_exponent_lt ha hy
  have hy12 : y1 < y2 := by rw [e2, e4]; exact rpow_lt_rpow_of_exponent_lt hb hx
  have ls : log (x2 / x1) = (y1 - y0) * log a := by
    rw [log_div x2p.ne' x1p.ne', lx1, e3, log_rpow a0]; ring
  have lt : log (y2 / y1) = (x1 - x0) * log b := by
    rw [log_div y2p.ne' y1p.ne', ly1, e4, log_rpow b0]; ring
  have key := slope_log (s := x2 / x1) (t := y2 / y1) ((one_lt_div x1p).2 hx12)
    ((div_lt_div_iff₀ x1p y1p).2 (by linarith))
  rw [ls, lt] at key
  have k1 : (x1 - x0) * log b * (x2 - x1) * y1 < (y1 - y0) * log a * (y2 - y1) * x1 := by
    have := mul_lt_mul_of_pos_right key (mul_pos x1p y1p)
    have e5 : (x1 - x0) * log b * (x2 / x1 - 1) * (x1 * y1)
        = (x1 - x0) * log b * (x2 - x1) * y1 := by field_simp
    have e6 : (y1 - y0) * log a * (y2 / y1 - 1) * (x1 * y1)
        = (y1 - y0) * log a * (y2 - y1) * x1 := by field_simp
    linarith
  have k2 : (y1 - y0) * x1 ≤ (x1 - x0) * y1 := by nlinarith
  have k3 : (x2 - x1) * log b < (y2 - y1) * log a := by
    have h1 : (y1 - y0) * x1 * (log a * (y2 - y1)) ≤ (x1 - x0) * y1 * (log a * (y2 - y1)) :=
      mul_le_mul_of_nonneg_right k2 (mul_nonneg la.le (by linarith))
    have h2 : 0 < (x1 - x0) * y1 := mul_pos (by linarith) y1p
    refine lt_of_mul_lt_mul_left ?_ h2.le
    nlinarith
  have k4 : b ^ (x2 - x1) < a ^ (y2 - y1) := by
    rw [rpow_def_of_pos b0, rpow_def_of_pos a0]; exact exp_lt_exp.2 (by linarith)
  have e7 : b ^ x2 = y2 * b ^ (x2 - x1) := by rw [e4, ← rpow_add b0]; ring_nf
  have e8 : a ^ y2 = x2 * a ^ (y2 - y1) := by rw [e3, ← rpow_add a0]; ring_nf
  rw [e7, e8]
  have := mul_lt_mul_of_pos_left k4 (mul_pos y2p x2p)
  linarith

/-- One step to an odd index. -/
lemma step_odd (ha : 1 < a) (hb : 1 < b) {x0 y0 x1 y1 x2 y2 x3 y3 : ℝ}
    (hx02 : x0 < x2) (hy02 : y0 < y2) (hx13 : x1 < x3) (hy13 : y1 < y3)
    (e1 : x1 = a ^ y0) (e2 : y1 = b ^ x0) (e3 : x2 = a ^ y1) (e4 : y2 = b ^ x1)
    (e5 : x3 = a ^ y2) (e6 : y3 = b ^ x2) (h22 : x2 < y2) (hx2 : 1 < x2)
    (h02 : y0 * x2 ≤ y2 * x0) (h32 : y3 * x2 < y2 * x3) :
    y2 * a ^ y3 < b ^ x3 * x2 := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have la := log_pos ha
  have lb := log_pos hb
  have lx1 : log x1 = y0 * log a := by rw [e1, log_rpow a0]
  have ly1 : log y1 = x0 * log b := by rw [e2, log_rpow b0]
  have x1p : 0 < x1 := e1 ▸ rpow_pos_of_pos a0 _
  have y1p : 0 < y1 := e2 ▸ rpow_pos_of_pos b0 _
  have x2p : 0 < x2 := by linarith
  have y2p : 0 < y2 := by linarith
  have x3p : 0 < x3 := by linarith
  have y3p : 0 < y3 := by linarith
  have k3 : (y3 - y1) * log a < (x3 - x1) * log b := by
    rcases le_or_gt (y3 * x1) (y1 * x3) with hc | hc
    · have l1 : y1 * log a < x1 * log b := by
        have := log_lt_log x2p h22
        rwa [e3, e4, log_rpow a0, log_rpow b0] at this
      have l0 : 0 < y1 * log a := mul_pos y1p la
      have h1 : (y3 - y1) * x1 ≤ (x3 - x1) * y1 := by nlinarith
      have h2 : (y3 - y1) * x1 * (y1 * log a) ≤ (x3 - x1) * y1 * (y1 * log a) :=
        mul_le_mul_of_nonneg_right h1 l0.le
      have h3 : (x3 - x1) * y1 * (y1 * log a) < (x3 - x1) * y1 * (x1 * log b) :=
        mul_lt_mul_of_pos_left l1 (mul_pos (by linarith) y1p)
      refine lt_of_mul_lt_mul_left ?_ (mul_pos x1p y1p).le
      linarith
    · have ls : log (x3 / x1) = (y2 - y0) * log a := by
        rw [log_div x3p.ne' x1p.ne', lx1, e5, log_rpow a0]; ring
      have lt : log (y3 / y1) = (x2 - x0) * log b := by
        rw [log_div y3p.ne' y1p.ne', ly1, e6, log_rpow b0]; ring
      have key := slope_mul_log (s := x3 / x1) (t := y3 / y1) ((one_lt_div x1p).2 hx13)
        ((div_lt_div_iff₀ x1p y1p).2 (by linarith))
      rw [ls, lt] at key
      have k1 : x3 * (y2 - y0) * log a * (y3 - y1) < y3 * (x2 - x0) * log b * (x3 - x1) := by
        have := mul_lt_mul_of_pos_right key (mul_pos x1p y1p)
        have e7 : x3 / x1 * ((y2 - y0) * log a) * (y3 / y1 - 1) * (x1 * y1)
            = x3 * (y2 - y0) * log a * (y3 - y1) := by field_simp
        have e8 : y3 / y1 * ((x2 - x0) * log b) * (x3 / x1 - 1) * (x1 * y1)
            = y3 * (x2 - x0) * log b * (x3 - x1) := by field_simp
        linarith
      have k2 : y3 * (x2 - x0) ≤ x3 * (y2 - y0) := by
        have h1 : y3 * (x2 - x0) * x2 ≤ y2 * x3 * (x2 - x0) := by
          have := mul_le_mul_of_nonneg_right h32.le (show 0 ≤ x2 - x0 by linarith)
          linarith
        have h2 : y2 * (x2 - x0) ≤ x2 * (y2 - y0) := by nlinarith
        have h3 : y2 * (x2 - x0) * x3 ≤ x2 * (y2 - y0) * x3 := mul_le_mul_of_nonneg_right h2 x3p.le
        refine le_of_mul_le_mul_right ?_ x2p
        linarith
      have h1 : y3 * (x2 - x0) * (log b * (x3 - x1)) ≤ x3 * (y2 - y0) * (log b * (x3 - x1)) :=
        mul_le_mul_of_nonneg_right k2 (mul_nonneg lb.le (by linarith))
      have h2 : 0 < x3 * (y2 - y0) := mul_pos x3p (by linarith)
      refine lt_of_mul_lt_mul_left ?_ h2.le
      linarith
  have k4 : a ^ (y3 - y1) < b ^ (x3 - x1) := by
    rw [rpow_def_of_pos b0, rpow_def_of_pos a0]; exact exp_lt_exp.2 (by linarith)
  have e7 : b ^ x3 = y2 * b ^ (x3 - x1) := by rw [e4, ← rpow_add b0]; ring_nf
  have e8 : a ^ y3 = x2 * a ^ (y3 - y1) := by rw [e3, ← rpow_add a0]; ring_nf
  rw [e7, e8]
  have := mul_lt_mul_of_pos_left k4 (mul_pos y2p x2p)
  linarith


/-! ## Theorem 2.1 of the source -/

lemma pos_mono (ha : 1 < a) (hb : 1 < b) (n : ℕ) :
    1 ≤ A a b n ∧ 1 ≤ B a b n ∧ A a b n < A a b (n + 1) ∧ B a b n < B a b (n + 1) := by
  induction n with
  | zero => simp [ha, hb]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    exact ⟨h1.trans h3.le, h2.trans h4.le, rpow_lt_rpow_of_exponent_lt ha h4,
      rpow_lt_rpow_of_exponent_lt hb h3⟩

lemma A_pos (ha : 1 < a) (hb : 1 < b) (n : ℕ) : 0 < A a b n := by
  linarith [(pos_mono ha hb n).1]
lemma B_pos (ha : 1 < a) (hb : 1 < b) (n : ℕ) : 0 < B a b n := by
  linarith [(pos_mono ha hb n).2.1]
lemma A_strictMono (ha : 1 < a) (hb : 1 < b) : StrictMono (A a b) :=
  strictMono_nat_of_lt_succ fun n => (pos_mono ha hb n).2.2.1
lemma B_strictMono (ha : 1 < a) (hb : 1 < b) : StrictMono (B a b) :=
  strictMono_nat_of_lt_succ fun n => (pos_mono ha hb n).2.2.2

/-- Fractions compared by cross multiplication: `y/x < q/p` and `q/p < v/u` give `y/x < v/u`. -/
lemma cross_trans {x y p q u v : ℝ} (hx : 0 < x) (hp : 0 < p) (hu : 0 < u)
    (h1 : y * p < q * x) (h2 : q * u < v * p) : y * u < v * x := by
  rw [← div_lt_div_iff₀ hx hp] at h1
  rw [← div_lt_div_iff₀ hp hu] at h2
  rw [← div_lt_div_iff₀ hx hu]
  exact h1.trans h2

/-- Theorem 2.1 of the source, with fractions multiplied out:
`b_{2m+2}/a_{2m+2} < b_{2m+1}/a_{2m+1} < b_{2m+3}/a_{2m+3}`. Also `a_{2m+1} < b_{2m+1}`. -/
theorem ratios (ha : 1 < a) (hab : a < b) (m : ℕ) :
    B a b (2 * m + 2) * A a b (2 * m + 1) < B a b (2 * m + 1) * A a b (2 * m + 2) ∧
    B a b (2 * m + 1) * A a b (2 * m + 3) < B a b (2 * m + 3) * A a b (2 * m + 1) ∧
    A a b (2 * m + 1) < B a b (2 * m + 1) := by
  have hb : 1 < b := ha.trans hab
  have sA := A_strictMono ha hb
  have sB := B_strictMono ha hb
  have pA := A_pos ha hb
  have pB := B_pos ha hb
  induction m with
  | zero =>
    have h1 : B a b 2 * A a b 1 < B a b 1 * A a b 2 :=
      step_even ha hb (x0 := 0) (y0 := 0) (x1 := 1) (y1 := 1) (x2 := A a b 1) (y2 := B a b 1)
        one_pos one_pos (by simp) (by simp) (by simp) (by simp) (by simp) (by simpa using hab)
    exact ⟨h1, step_odd ha hb (x0 := 0) (y0 := 0) (x1 := 1) (y1 := 1) (x2 := A a b 1)
      (y2 := B a b 1) (x3 := A a b 2) (y3 := B a b 2) (pA 1) (pB 1)
      (sA (show 0 < 2 by norm_num)) (sB (show 0 < 2 by norm_num)) (by simp) (by simp) (by simp)
      (by simp) rfl rfl (by simpa using hab) (by simpa using ha) (by simp) h1, by simpa using hab⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h12 := cross_trans (pA (2 * m + 2)) (pA (2 * m + 1)) (pA (2 * m + 3)) h1 h2
    have h4 : B a b (2 * m + 4) * A a b (2 * m + 3) < B a b (2 * m + 3) * A a b (2 * m + 4) :=
      step_even ha hb (sA (show 2 * m + 1 < 2 * m + 2 by omega))
        (sB (show 2 * m + 1 < 2 * m + 2 by omega)) rfl rfl rfl rfl h1.le h12
    have h5 : A a b (2 * m + 3) < B a b (2 * m + 3) := by
      have h6 := mul_lt_mul_of_pos_right h3 (pA (2 * m + 3))
      refine lt_of_mul_lt_mul_right ?_ (pA (2 * m + 1)).le
      linarith
    exact ⟨h4, step_odd ha hb (sA (show 2 * m + 1 < 2 * m + 3 by omega))
      (sB (show 2 * m + 1 < 2 * m + 3 by omega)) (sA (show 2 * m + 2 < 2 * m + 4 by omega))
      (sB (show 2 * m + 2 < 2 * m + 4 by omega)) rfl rfl rfl rfl rfl rfl h5
      (sA (show 0 < 2 * m + 3 by omega)) h2.le h4, h5⟩

/-! ## Once reversed, always reversed -/

lemma log_A (ha : 1 < a) (n : ℕ) : log (A a b (n + 1)) = log a * B a b n := by
  rw [A_succ, log_rpow (by linarith), mul_comm]
lemma log_B (hb : 1 < b) (n : ℕ) : log (B a b (n + 1)) = log b * A a b n := by
  rw [B_succ, log_rpow (by linarith), mul_comm]

lemma le_iff (ha : 1 < a) (hb : 1 < b) (n : ℕ) :
    A a b (n + 1) ≤ B a b (n + 1) ↔ log a * B a b n ≤ log b * A a b n := by
  rw [← log_A ha, ← log_B hb, log_le_log_iff (A_pos ha hb _) (B_pos ha hb _)]
lemma lt_iff (ha : 1 < a) (hb : 1 < b) (n : ℕ) :
    A a b (n + 1) < B a b (n + 1) ↔ log a * B a b n < log b * A a b n := by
  rw [← log_A ha, ← log_B hb, log_lt_log_iff (A_pos ha hb _) (B_pos ha hb _)]

/-- If `a_{2m+4} ≤ b_{2m+4}`, then `a_{2m+2} < b_{2m+2}`. -/
theorem even_back (ha : 1 < a) (hab : a < b) (m : ℕ)
    (h : A a b (2 * m + 4) ≤ B a b (2 * m + 4)) : A a b (2 * m + 2) < B a b (2 * m + 2) := by
  have hb : 1 < b := ha.trans hab
  rw [le_iff ha hb] at h
  rw [lt_iff ha hb]
  have h1 := mul_lt_mul_of_pos_left (ratios ha hab m).2.1 (log_pos ha)
  have h2 := mul_le_mul_of_nonneg_right h (A_pos ha hb (2 * m + 1)).le
  refine lt_of_mul_lt_mul_right ?_ (A_pos ha hb (2 * m + 3)).le
  linarith

lemma even_back_all (ha : 1 < a) (hab : a < b) (m j : ℕ)
    (h : A a b (2 * (m + j) + 2) ≤ B a b (2 * (m + j) + 2)) :
    A a b (2 * m + 2) ≤ B a b (2 * m + 2) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih (even_back ha hab (m + j) h).le

/-! ## Limits -/

/-- If `a_n` does not tend to infinity, both sequences have limits `x < y` with
`x = a ^ y` and `y = b ^ x`. -/
lemma limits (ha : 1 < a) (hab : a < b) (h : ¬ Tendsto (A a b) atTop atTop) :
    ∃ x y, Tendsto (A a b) atTop (𝓝 x) ∧ Tendsto (B a b) atTop (𝓝 y) ∧
      x = a ^ y ∧ y = b ^ x ∧ 1 < x ∧ x < y := by
  have hb : 1 < b := ha.trans hab
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  obtain h' | ⟨x, hx⟩ := tendsto_atTop_of_monotone (A_strictMono ha hb).monotone
  · exact absurd h' h
  have hB : Tendsto (B a b) atTop (𝓝 (b ^ x)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact ((continuous_const_rpow b0.ne').tendsto x).comp hx
  have hA : x = a ^ (b ^ x) := by
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 hx) ?_
    exact ((continuous_const_rpow a0.ne').tendsto (b ^ x)).comp hB
  have x1 : 1 < x := by
    have := (A_strictMono ha hb).monotone.ge_of_tendsto hx 1
    rw [A_one] at this; linarith
  have y0 : 0 < b ^ x := rpow_pos_of_pos b0 x
  refine ⟨x, b ^ x, hx, hB, hA, rfl, x1, ?_⟩
  by_contra hc
  push Not at hc
  have e1 : log x = b ^ x * log a := by nth_rw 1 [hA]; rw [log_rpow a0]
  have e2 : log (b ^ x) = x * log b := log_rpow b0 x
  have h1 := log_le_log y0 hc
  have h2 := log_lt_log a0 hab
  have h3 := mul_lt_mul_of_pos_left h2 y0
  have h4 := mul_le_mul_of_nonneg_right hc (log_pos hb).le
  linarith

/-- In the bounded case the order is never reversed. -/
theorem even_lt_of_bounded (ha : 1 < a) (hab : a < b) (h : ¬ Tendsto (A a b) atTop atTop)
    (m : ℕ) : A a b (2 * m + 2) < B a b (2 * m + 2) := by
  obtain ⟨x, y, hx, hy, -, -, -, hxy⟩ := limits ha hab h
  by_contra hc
  push Not at hc
  have h1 : ∀ j, B a b (2 * (m + j) + 2) ≤ A a b (2 * (m + j) + 2) := by
    intro j
    by_contra h2
    push Not at h2
    have h3 := even_back_all ha hab m j h2.le
    rcases j with _ | j
    · exact absurd h2 (not_lt.2 hc)
    · exact absurd (even_back ha hab m (even_back_all ha hab (m + 1) j
        (by rw [show m + 1 + j = m + (j + 1) by ring]; exact h2.le))) (not_lt.2 hc)
  have ht : Tendsto (fun j : ℕ => 2 * (m + j) + 2) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id]; omega) tendsto_id
  exact absurd (le_of_tendsto_of_tendsto' (hy.comp ht) (hx.comp ht) h1) (not_le.2 hxy)

/-- In the unbounded case the order is reversed at all large even indices. -/
theorem even_reversed_of_unbounded (ha : 1 < a) (hab : a < b) (h : Tendsto (A a b) atTop atTop) :
    ∃ M : ℕ, ∀ m ≥ M, B a b (2 * m + 2) < A a b (2 * m + 2) := by
  have hb : 1 < b := ha.trans hab
  by_contra hc
  push Not at hc
  have hall : ∀ m, A a b (2 * m + 2) ≤ B a b (2 * m + 2) := by
    intro m
    obtain ⟨k, hk, h1⟩ := hc m
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact even_back_all ha hab m j h1
  have la := log_pos ha
  have lab : log a < log b := log_lt_log (by linarith) hab
  set α := log a with hα
  set β := log b with hβ
  have hC : 0 < log (β / α) := log_pos ((one_lt_div la).2 lab)
  have hρ : 1 < (α + β) / (2 * α) := by rw [one_lt_div (by linarith)]; linarith
  have hκ : 0 < log ((α + β) / (2 * α)) := log_pos hρ
  set C := log (β / α) with hCdef
  set κ := log ((α + β) / (2 * α)) with hκdef
  have pA := A_pos ha hb
  have pB := B_pos ha hb
  -- large values
  obtain ⟨N, hN⟩ := (h.eventually_gt_atTop (max (2 * C / (β - α)) (2 * C / (κ * α ^ 2)))).exists
  have g : ∀ n ≥ N, 2 * C < A a b n * (β - α) ∧ 2 * C < A a b n * (κ * α ^ 2) := by
    intro n hn
    have h1 := lt_of_lt_of_le hN ((A_strictMono ha hb).monotone hn)
    exact ⟨(div_lt_iff₀ (by linarith)).1 ((le_max_left _ _).trans_lt h1),
      (div_lt_iff₀ (by positivity)).1 ((le_max_right _ _).trans_lt h1)⟩
  obtain ⟨r1, r2, r3⟩ := ratios ha hab N
  -- the odd ratios are at most `β / α`
  have o3 : α * B a b (2 * N + 3) ≤ β * A a b (2 * N + 3) :=
    (le_iff ha hb _).1 (hall (N + 1))
  have d2 : β * A a b (2 * N + 2) - α * B a b (2 * N + 2) ≤ C := by
    have h1 := log_A (a := a) (b := b) ha (2 * N + 2)
    have h2 := log_B (a := a) (b := b) hb (2 * N + 2)
    rw [← hα] at h1
    rw [← hβ] at h2
    rw [← h1, ← h2, ← log_div (pB _).ne' (pA _).ne']
    refine log_le_log (div_pos (pB _) (pA _)) ?_
    rw [div_le_div_iff₀ (pA _) la]
    linarith
  have d1 : κ ≤ β * A a b (2 * N + 1) - α * B a b (2 * N + 1) := by
    have h1 := log_A (a := a) (b := b) ha (2 * N + 1)
    have h2 := log_B (a := a) (b := b) hb (2 * N + 1)
    rw [← hα] at h1
    rw [← hβ] at h2
    rw [← h1, ← h2, ← log_div (pB _).ne' (pA _).ne']
    refine log_le_log (by linarith) ?_
    rw [div_le_div_iff₀ (by linarith) (pA _)]
    have := (g (2 * N + 2) (by omega)).1
    nlinarith
  -- `κ a_{2N+2} ≤ C a_{2N+1}`
  have k1 : κ * A a b (2 * N + 2) ≤ C * A a b (2 * N + 1) := by
    have h1 := mul_le_mul_of_nonneg_right d1 (pA (2 * N + 2)).le
    have h2 := mul_le_mul_of_nonneg_right d2 (pA (2 * N + 1)).le
    have h3 := mul_lt_mul_of_pos_left r1 la
    linarith
  -- but `a_{2N+2} ≥ exp (α a_{2N+1})`
  have k2 : (α * A a b (2 * N + 1)) ^ 2 / 2 ≤ A a b (2 * N + 2) := by
    have h1 : exp (α * A a b (2 * N + 1)) ≤ A a b (2 * N + 2) := by
      have h2 : A a b (2 * N + 2) = exp (α * B a b (2 * N + 1)) := by
        rw [A_succ (2 * N + 1), rpow_def_of_pos (by linarith)]
      rw [h2]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left r3.le la.le)
    have h2 := quadratic_le_exp_of_nonneg (mul_pos la (pA (2 * N + 1))).le
    have h3 := mul_pos la (pA (2 * N + 1))
    linarith
  have k3 := (g (2 * N + 1) (by omega)).2
  have k4 := mul_lt_mul_of_pos_right k3 (pA (2 * N + 1))
  have k5 := mul_le_mul_of_nonneg_left k2 hκ.le
  nlinarith

/-! ## The boundary -/

/-- The smaller base, `exp (u e^(-1/u))`. -/
def base (u : ℝ) : ℝ := exp (u * exp (-1 / u))
/-- The largest `b` for which the towers with bases `base u` and `b` stay bounded. -/
def boundary (u : ℝ) : ℝ := exp (exp (-u) / u)

/-- Every `a` with `1 < a < e^(1/e)` is `base u` for exactly one `u` between 0 and 1. -/
theorem existsUnique_base (ha : 1 < a) (h : a < exp (exp (-1))) :
    ∃! u, (0 < u ∧ u < 1) ∧ a = base u := by
  have la := log_pos ha
  have h1 : log a < exp (-1) := (log_lt_iff_lt_exp (by linarith)).2 h
  have e1 : exp (-1) < 1 := by rw [exp_lt_one_iff]; norm_num
  have mono : ∀ u v : ℝ, 0 < u → u < v → u * exp (-1 / u) < v * exp (-1 / v) := by
    intro u v hu huv
    refine mul_lt_mul'' huv (exp_lt_exp.2 ?_) hu.le (exp_pos _).le
    rw [div_lt_div_iff₀ hu (hu.trans huv)]; linarith
  have cont : ContinuousOn (fun u : ℝ => u * exp (-1 / u)) (Icc (log a) 1) := by
    refine continuousOn_id.mul (continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun x hx => ?_))
    exact (la.trans_le hx.1).ne'
  have hmem : log a ∈ Ioo (log a * exp (-1 / log a)) (1 * exp (-1 / 1)) := by
    constructor
    · have : exp (-1 / log a) < 1 := by
        rw [exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) la
      nlinarith
    · simpa using h1
  obtain ⟨u, hu, hu2⟩ := intermediate_value_Ioo (by linarith) cont hmem
  have u0 : 0 < u := la.trans hu.1
  refine ⟨u, ⟨⟨u0, hu.2⟩, ?_⟩, ?_⟩
  · simp only at hu2
    rw [base, hu2, exp_log (by linarith)]
  · rintro v ⟨⟨v0, -⟩, hv⟩
    simp only at hu2
    have h3 : v * exp (-1 / v) = u * exp (-1 / u) := by
      rw [hu2, hv, base, log_exp]
    rcases lt_trichotomy v u with h4 | h4 | h4
    · exact absurd h3 (mono v u v0 h4).ne
    · exact h4
    · exact absurd h3 (mono u v u0 h4).ne'

lemma one_lt_base {u : ℝ} (hu : 0 < u) : 1 < base u := by
  rw [base, one_lt_exp_iff]; positivity

/-- The boundary is above the smaller base. -/
theorem base_lt_boundary {u : ℝ} (hu : 0 < u) (hu1 : u < 1) : base u < boundary u := by
  rw [base, boundary, exp_lt_exp, lt_div_iff₀ hu]
  have h1 : exp (-1 / u) < exp (-u) := by
    rw [exp_lt_exp, div_lt_iff₀ hu]; nlinarith
  have h2 : u * u < 1 := by nlinarith
  have h3 := exp_pos (-1 / u)
  nlinarith

/-- For `b` up to the boundary both sequences are bounded. -/
lemma bounded_of_le_boundary {u : ℝ} (hu : 0 < u) (hb : 1 < b) (h : b ≤ boundary u) (n : ℕ) :
    A (base u) b n ≤ exp u ∧ B (base u) b n ≤ exp (1 / u) := by
  have ha := one_lt_base hu
  induction n with
  | zero => simp [hu.le]
  | succ n ih =>
    have lb : log b ≤ exp (-u) / u := (log_le_iff_le_exp (by linarith)).2 h
    constructor
    · rw [A_succ, rpow_def_of_pos (by linarith), exp_le_exp, base, log_exp]
      calc u * exp (-1 / u) * B (base u) b n ≤ u * exp (-1 / u) * exp (1 / u) :=
            mul_le_mul_of_nonneg_left ih.2 (by positivity)
        _ = u := by rw [mul_assoc, ← exp_add]; ring_nf; simp
    · rw [B_succ, rpow_def_of_pos (by linarith), exp_le_exp]
      calc log b * A (base u) b n ≤ exp (-u) / u * exp u :=
            mul_le_mul lb ih.1 (A_pos ha hb n).le (by positivity)
        _ = 1 / u := by rw [div_mul_eq_mul_div, ← exp_add]; simp

/-- A limit exists only up to the boundary. -/
lemma log_le_of_solution {u x y : ℝ} (hu : 0 < u) (hb : 1 < b) (hx : 1 < x) (hy : 0 < y)
    (e1 : x = base u ^ y) (e2 : y = b ^ x) : log b ≤ exp (-u) / u := by
  have ha := one_lt_base hu
  have hα : log (base u) = u * exp (-1 / u) := by rw [base, log_exp]
  have hs := log_pos hx
  have l1 : log x = y * (u * exp (-1 / u)) := by
    rw [← hα]; nth_rw 1 [e1]; rw [log_rpow (by linarith)]
  have l2 : log y = x * log b := by nth_rw 1 [e2]; rw [log_rpow (by linarith)]
  have l3 : log y = log (log x / u) + 1 / u := by
    have : log x / u = y * exp (-1 / u) := by rw [l1]; field_simp
    rw [this, log_mul hy.ne' (exp_pos _).ne', log_exp]; ring
  have l4 : log (log x / u) ≤ log x / u - 1 := log_le_sub_one_of_pos (by positivity)
  have l5 : log x - u + 1 ≤ exp (log x - u) := add_one_le_exp _
  have l6 : exp (log x - u) = x * exp (-u) := by
    rw [sub_eq_add_neg, exp_add, exp_log (by linarith)]
  have l7 : log x / u - 1 + 1 / u = (log x - u + 1) / u := by field_simp
  have l8 : (log x - u + 1) / u ≤ x * exp (-u) / u := by
    rw [← l6]; exact div_le_div_of_nonneg_right l5 hu.le
  refine le_of_mul_le_mul_left ?_ (show 0 < x by linarith)
  rw [← l2, l3, ← mul_div_assoc]
  linarith

/-! ## The theorem -/

/-- **Part 1.** Let `a = base u`, `0 < u < 1`. If `a < b ≤ boundary u`, then `a_n < b_n` for every
even `n` (and for every odd `n` by `ratios`). -/
theorem even_lt {u : ℝ} (hu : 0 < u) (hab : base u < b) (hb : b ≤ boundary u) (m : ℕ) :
    A (base u) b (2 * m + 2) < B (base u) b (2 * m + 2) := by
  have ha := one_lt_base hu
  refine even_lt_of_bounded ha hab (fun h => ?_) m
  obtain ⟨n, hn⟩ := (h.eventually_gt_atTop (exp u)).exists
  exact absurd (bounded_of_le_boundary hu (ha.trans hab) hb n).1 (not_le.2 hn)

/-- **Part 2.** If `b > boundary u`, then `a_n > b_n` for all large even `n`. -/
theorem even_reversed {u : ℝ} (hu : 0 < u) (hab : base u < b) (hb : boundary u < b) :
    ∃ M : ℕ, ∀ m ≥ M, B (base u) b (2 * m + 2) < A (base u) b (2 * m + 2) := by
  have ha := one_lt_base hu
  refine even_reversed_of_unbounded ha hab ?_
  by_contra h
  obtain ⟨x, y, -, -, e1, e2, x1, xy⟩ := limits ha hab h
  have h1 := log_le_of_solution hu (ha.trans hab) x1 (by linarith) e1 e2
  have h2 := (log_le_iff_le_exp (by linarith)).1 h1
  exact absurd h2 (not_le.2 hb)

/-- **Part 3.** If `a ≥ e^(1/e)` and `b > a`, then `a_n > b_n` for all large even `n`. -/
theorem even_reversed_of_large (ha : exp (exp (-1)) ≤ a) (hab : a < b) :
    ∃ M : ℕ, ∀ m ≥ M, B a b (2 * m + 2) < A a b (2 * m + 2) := by
  have ha1 : 1 < a := lt_of_lt_of_le (by rw [one_lt_exp_iff]; exact exp_pos _) ha
  refine even_reversed_of_unbounded ha1 hab ?_
  by_contra h
  obtain ⟨x, y, -, -, e1, -, x1, xy⟩ := limits ha1 hab h
  have h1 : exp (-1) ≤ log a := (le_log_iff_exp_le (by linarith)).2 ha
  have h2 : log x = y * log a := by nth_rw 1 [e1]; rw [log_rpow (by linarith)]
  have h3 : log x ≤ x * exp (-1) := by
    have h4 := add_one_le_exp (log x - 1)
    rw [sub_eq_add_neg, exp_add, exp_log (by linarith)] at h4
    linarith
  have h5 := exp_pos (-1)
  have h6 : x * exp (-1) < y * log a :=
    mul_lt_mul xy h1 h5 (by linarith)
  linarith

/-! ## The threshold -/

/-- The values `b > a` for which `a_n < b_n` fails. -/
def reversed (a : ℝ) (n : ℕ) : Set ℝ := {b | a < b ∧ B a b n ≤ A a b n}

/-- The first reversal at index `2m+2`. No form of Conjecture 3.1 is used. -/
def firstReversal (a : ℝ) (m : ℕ) : ℝ := sInf (reversed a (2 * m + 2))

/-- `ε` is a threshold for `a` and `n` in the sense of Conjecture 3.1 of the source, for `b > a`. -/
def IsThreshold (a : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ b, a < b → (b < a + ε ↔ A a b n < B a b n) ∧ (b = a + ε ↔ A a b n = B a b n) ∧
    (a + ε < b ↔ B a b n < A a b n)

/-- What the limits need: up to `t` nothing is reversed, and above `t` everything is at last. -/
lemma tendsto_firstReversal_aux {t : ℝ} (ht : a ≤ t)
    (h1 : ∀ b, a < b → b ≤ t → ∀ m : ℕ, A a b (2 * m + 2) < B a b (2 * m + 2))
    (h2 : ∀ b, t < b → ∃ M : ℕ, ∀ m ≥ M, B a b (2 * m + 2) < A a b (2 * m + 2)) :
    Tendsto (firstReversal a) atTop (𝓝 t) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, hM⟩ := h2 (t + δ / 2) (by linarith)
  refine ⟨M, fun m hm => ?_⟩
  have hmem : t + δ / 2 ∈ reversed a (2 * m + 2) := ⟨by linarith, (hM m hm).le⟩
  have lb : ∀ b ∈ reversed a (2 * m + 2), t ≤ b := by
    intro b hb
    by_contra hc
    push Not at hc
    exact absurd (h1 b hb.1 hc.le m) (not_lt.2 hb.2)
  have u1 : firstReversal a m ≤ t + δ / 2 := csInf_le ⟨t, lb⟩ hmem
  have u2 : t ≤ firstReversal a m := le_csInf ⟨_, hmem⟩ lb
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma tendsto_threshold_aux {t : ℝ} (ht : a ≤ t) (ε : ℕ → ℝ) (h0 : ∀ m, 0 ≤ ε m)
    (hε : ∀ m, IsThreshold a (2 * m + 2) (ε m))
    (h1 : ∀ b, a < b → b ≤ t → ∀ m : ℕ, A a b (2 * m + 2) < B a b (2 * m + 2))
    (h2 : ∀ b, t < b → ∃ M : ℕ, ∀ m ≥ M, B a b (2 * m + 2) < A a b (2 * m + 2)) :
    Tendsto ε atTop (𝓝 (t - a)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, hM⟩ := h2 (t + δ / 2) (by linarith)
  refine ⟨M, fun m hm => ?_⟩
  have u1 := ((hε m (t + δ / 2) (by linarith)).2.2).2 (hM m hm)
  have u2 : t - a ≤ ε m := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, sub_self]; exact h0 m
    · linarith [((hε m t h).1).2 (h1 t h le_rfl m)]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- For `1 < a < e^(1/e)` the first reversal tends to the boundary, which is above `a`. -/
theorem tendsto_firstReversal {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    Tendsto (firstReversal (base u)) atTop (𝓝 (boundary u)) :=
  tendsto_firstReversal_aux (base_lt_boundary hu hu1).le
    (fun _ h1 h2 => even_lt hu h1 h2)
    (fun _ h => even_reversed hu ((base_lt_boundary hu hu1).trans h) h)

/-- For `a ≥ e^(1/e)` it tends to `a`, as conjectured. -/
theorem tendsto_firstReversal_of_large (ha : exp (exp (-1)) ≤ a) :
    Tendsto (firstReversal a) atTop (𝓝 a) :=
  tendsto_firstReversal_aux le_rfl (fun _ h1 h2 => absurd h1 (not_lt.2 h2))
    (fun _ h => even_reversed_of_large ha h)

/-- The limit of the numbers `ε` of Conjecture 3.1, if they exist, for `1 < a < e^(1/e)`. -/
theorem tendsto_threshold {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (ε : ℕ → ℝ) (h0 : ∀ m, 0 ≤ ε m)
    (hε : ∀ m, IsThreshold (base u) (2 * m + 2) (ε m)) :
    Tendsto ε atTop (𝓝 (boundary u - base u)) :=
  tendsto_threshold_aux (base_lt_boundary hu hu1).le ε h0 hε
    (fun _ h1 h2 => even_lt hu h1 h2)
    (fun _ h => even_reversed hu ((base_lt_boundary hu hu1).trans h) h)

/-- The limit of the numbers `ε` of Conjecture 3.1, if they exist, for `a ≥ e^(1/e)`. -/
theorem tendsto_threshold_of_large (ha : exp (exp (-1)) ≤ a) (ε : ℕ → ℝ) (h0 : ∀ m, 0 ≤ ε m)
    (hε : ∀ m, IsThreshold a (2 * m + 2) (ε m)) : Tendsto ε atTop (𝓝 0) := by
  simpa using tendsto_threshold_aux le_rfl ε h0 hε
    (fun _ h1 h2 => absurd h1 (not_lt.2 h2)) (fun _ h => even_reversed_of_large ha h)

/-! ## The example a = 1.1, b = 2 -/

/-- For `a = 1.1`, `b = 2`: `a_n ≤ 1.5` and `b_n ≤ 3` for all `n`. -/
theorem example_bounds (n : ℕ) : A (11 / 10) 2 n ≤ 3 / 2 ∧ B (11 / 10) 2 n ≤ 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    constructor
    · rw [A_succ]
      calc ((11 : ℝ) / 10) ^ B (11 / 10) 2 n ≤ (11 / 10) ^ (3 : ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num) ih.2
        _ ≤ 3 / 2 := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
    · rw [B_succ]
      calc (2 : ℝ) ^ A (11 / 10) 2 n ≤ 2 ^ (3 / 2 : ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num) ih.1
        _ ≤ 3 := by
            refine (sq_le_sq₀ (by positivity) (by norm_num)).1 ?_
            rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num

/-- For `a = 1.1`, `b = 2` the order is never reversed. -/
theorem example_lt (n : ℕ) : A (11 / 10) 2 (n + 1) < B (11 / 10) 2 (n + 1) := by
  have h1 := (example_bounds (n + 1)).1
  have h2 : B (11 / 10) 2 1 ≤ B (11 / 10) 2 (n + 1) :=
    (B_strictMono (by norm_num) (by norm_num)).monotone (by omega)
  rw [B_one] at h2
  linarith

/-- Hence every threshold for `a = 1.1` is above `0.9`, for every index. -/
theorem example_threshold (n : ℕ) (ε : ℝ) (h : IsThreshold (11 / 10) (n + 1) ε) : 9 / 10 < ε := by
  have := ((h 2 (by norm_num)).1).2 (example_lt n)
  linarith

/-- **Conjecture 3.2 is false**, stated with the first reversal. -/
theorem conjecture_false :
    ¬ ∀ a : ℝ, 1 < a → Tendsto (fun m => firstReversal a m - a) atTop (𝓝 0) := by
  intro h
  have ha : (11 / 10 : ℝ) < exp (exp (-1)) := by
    have h1 : 1 / 3 < exp (-1) := by
      rw [exp_neg, one_div]
      exact inv_strictAnti₀ (exp_pos 1) (by linarith [exp_one_lt_d9])
    linarith [add_one_le_exp (exp (-1))]
  obtain ⟨u, ⟨⟨u0, u1⟩, hu⟩, -⟩ := existsUnique_base (by norm_num) ha
  have h1 := h (11 / 10) (by norm_num)
  rw [hu] at h1
  have h2 := (tendsto_firstReversal u0 u1).sub_const (base u)
  have h3 := tendsto_nhds_unique h1 h2
  linarith [base_lt_boundary u0 u1]

end AlternatingPowerTowers

#print axioms AlternatingPowerTowers.ratios
#print axioms AlternatingPowerTowers.existsUnique_base
#print axioms AlternatingPowerTowers.even_lt
#print axioms AlternatingPowerTowers.even_reversed
#print axioms AlternatingPowerTowers.even_reversed_of_large
#print axioms AlternatingPowerTowers.tendsto_firstReversal
#print axioms AlternatingPowerTowers.tendsto_firstReversal_of_large
#print axioms AlternatingPowerTowers.tendsto_threshold
#print axioms AlternatingPowerTowers.tendsto_threshold_of_large
#print axioms AlternatingPowerTowers.example_lt
#print axioms AlternatingPowerTowers.example_threshold
#print axioms AlternatingPowerTowers.conjecture_false
