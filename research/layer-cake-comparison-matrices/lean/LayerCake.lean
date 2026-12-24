import Mathlib

/-!
# The Perron root of the layer-cake comparison matrices of even order

V. Čerňanová, W. W. Koczkodaj, *Special cases of pairwise comparisons matrices represented by
Toeplitz matrices*, arXiv 1703.03669, Hypothesis 6. See README.md in this folder.
-/

namespace LayerCake

open Finset

noncomputable section

/-- The layer-cake matrix `LPC(x, n)`: 1 on the diagonal; above it `x` if `j - i` is odd and `1/x` if
`j - i` is even; below it the reciprocals. -/
def LPC (x : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i = j then 1
  else if i < j then (if Odd ((j : ℕ) - i) then x else 1 / x)
  else (if Odd ((i : ℕ) - j) then 1 / x else x)

/-- `l` has a positive eigenvector: this characterises the Perron root of a positive matrix. -/
def IsPerron {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ A.mulVec v = l • v

/-- `T n r = tanh (n artanh r)`, written as a rational function. -/
def T (n : ℕ) (r : ℝ) : ℝ := ((1 + r) ^ n - (1 - r) ^ n) / ((1 + r) ^ n + (1 - r) ^ n)

/-! ### The function `T` -/

section T
variable {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
include h0 h1

lemma T_pos {n : ℕ} (hn : n ≠ 0) : 0 < T n r := by
  have := pow_lt_pow_left₀ (show 1 - r < 1 + r by linarith) (by linarith) hn
  have := pow_pos (show 0 < 1 - r by linarith) n
  have := pow_pos (show 0 < 1 + r by linarith) n
  exact div_pos (by linarith) (by linarith)

lemma T_nonneg (n : ℕ) : 0 ≤ T n r := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [T]
  · exact (T_pos h0 h1 hn).le

lemma T_lt_one (n : ℕ) : T n r < 1 := by
  have := pow_pos (show 0 < 1 - r by linarith) n
  have := pow_pos (show 0 < 1 + r by linarith) n
  rw [T, div_lt_one (by linarith)]; linarith

lemma T_succ (n : ℕ) : T (n + 1) r = (T n r + r) / (1 + r * T n r) := by
  have a := pow_pos (show 0 < 1 - r by linarith) n
  have b := pow_pos (show 0 < 1 + r by linarith) n
  have h2 : 0 < 1 + r * T n r := by nlinarith [T_nonneg h0 h1 n]
  rw [eq_div_iff h2.ne', T, T, pow_succ, pow_succ]
  generalize (1 - r) ^ n = p at *
  generalize (1 + r) ^ n = q at *
  have d : q + p ≠ 0 := by positivity
  have c : q * (1 + r) + p * (1 - r) ≠ 0 := by
    have := mul_pos a (show 0 < 1 - r by linarith)
    have := mul_pos b (show 0 < 1 + r by linarith)
    positivity
  rw [div_add' _ _ _ d, mul_div_assoc', one_add_div d, div_mul_div_comm, div_eq_div_iff (mul_ne_zero c d) d]
  ring

/-- The rational function `T` is what its name says. -/
theorem T_eq_tanh (n : ℕ) : T n r = Real.tanh (n * Real.artanh r) := by
  have a : 0 < 1 - r := by linarith
  have b : 0 < 1 + r := by linarith
  have e : Real.artanh r = (Real.log (1 + r) - Real.log (1 - r)) / 2 := by
    rw [Real.artanh_eq_half_log ⟨by linarith, h1.le⟩, Real.log_div b.ne' a.ne']; ring
  have k : ∀ y : ℝ, Real.tanh y = (Real.exp (2 * y) - 1) / (Real.exp (2 * y) + 1) := by
    intro y
    have := Real.exp_pos y
    rw [Real.tanh_eq, Real.exp_neg, two_mul, Real.exp_add]
    field_simp
  have x : Real.exp (2 * (n * Real.artanh r)) = (1 + r) ^ n / (1 - r) ^ n := by
    rw [e, show 2 * ((n : ℝ) * ((Real.log (1 + r) - Real.log (1 - r)) / 2))
      = n * Real.log (1 + r) - n * Real.log (1 - r) by ring, Real.exp_sub, Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log a, Real.exp_log b]
  have := pow_pos a n
  have := pow_pos b n
  rw [k, x, T]
  field_simp

/-- Upper bound: `tanh (n artanh r) ≤ n r`. -/
lemma T_le (n : ℕ) : T n r ≤ n * r := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    have h := T_nonneg h0 h1 n
    have h2 : 0 < 1 + r * T n r := by nlinarith
    rw [T_succ h0 h1, div_le_iff₀ h2]
    push_cast
    have : 0 ≤ ((n : ℝ) + 1) * r * (r * T n r) := by positivity
    nlinarith

/-- Lower bound: `tanh (n artanh r) ≥ n r / (1 + (n^2 - 1) r^2 / 3)`. -/
lemma le_T (n : ℕ) : n * r ≤ T n r * (1 + (n ^ 2 - 1) * r ^ 2 / 3) := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    have h := T_nonneg h0 h1 n
    have h2 : 0 < 1 + r * T n r := by nlinarith
    rw [T_succ h0 h1, div_mul_eq_mul_div, le_div_iff₀ h2]
    push_cast
    set t := T n r
    set m : ℝ := (n : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg n
    have hr : r ^ 2 < 1 := by nlinarith
    have hD : 0 < 1 + (m ^ 2 - 1) * r ^ 2 / 3 := by nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg r)]
    -- `m` is 0 or at least 1
    have hm' : m = 0 ∨ 1 ≤ m := by
      rcases Nat.eq_zero_or_pos n with h | h
      · left; simp [m, h]
      · right; exact Nat.one_le_cast.2 h
    have hc : 0 ≤ r * r ^ 4 / 9 * ((m ^ 2 - 1) * (m ^ 2 + 2 * m)) := by
      rcases hm' with h | h
      · simp [h]
      · have : 0 ≤ m ^ 2 - 1 := by nlinarith
        positivity
    have hs : 0 ≤ 1 + ((m + 1) ^ 2 - 1) * r ^ 2 / 3 - (m + 1) * r ^ 2 := by
      rcases hm' with h | h
      · simp only [h]; nlinarith
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (mul_nonneg hm (sq_nonneg r))]
    have e : (1 + (m ^ 2 - 1) * r ^ 2 / 3) *
        ((t + r) * (1 + ((m + 1) ^ 2 - 1) * r ^ 2 / 3) - (m + 1) * r * (1 + r * t))
        = (t * (1 + (m ^ 2 - 1) * r ^ 2 / 3) - m * r) *
            (1 + ((m + 1) ^ 2 - 1) * r ^ 2 / 3 - (m + 1) * r ^ 2)
          + r * r ^ 4 / 9 * ((m ^ 2 - 1) * (m ^ 2 + 2 * m)) := by ring
    have key := add_nonneg (mul_nonneg (sub_nonneg.2 ih) hs) hc
    rw [← e] at key
    linarith [nonneg_of_mul_nonneg_right key hD]

/-- `T n r` does not decrease in `r`, and `T n r / r` does not increase. -/
lemma T_mono_ratio (n : ℕ) {r' : ℝ} (h : r ≤ r') (h1' : r' < 1) :
    T n r ≤ T n r' ∧ T n r' * r ≤ T n r * r' := by
  have h0' : 0 < r' := h0.trans_le h
  induction n with
  | zero => simp [T]
  | succ n ih =>
    obtain ⟨m, k⟩ := ih
    have p := T_nonneg h0 h1 n
    have p' := T_nonneg h0' h1' n
    have o := T_lt_one h0 h1 n
    have o' := T_lt_one h0' h1' n
    have q : 0 < 1 + r * T n r := by nlinarith
    have q' : 0 < 1 + r' * T n r' := by nlinarith
    rw [T_succ h0 h1, T_succ h0' h1', div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ q' q, div_le_div_iff₀ q q']
    set t := T n r
    set t' := T n r'
    have rr : 0 ≤ 1 - r * r' := by nlinarith
    have tt : 0 ≤ 1 - t * t' := by nlinarith
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 m) rr, mul_nonneg (sub_nonneg.2 h) tt]
    · have a1 : r * t ≤ r' * t' := mul_le_mul h m p h0'.le
      have a2 : r ^ 2 ≤ r' ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 a2) (mul_nonneg p p'),
        mul_nonneg (mul_pos h0 h0').le (sub_nonneg.2 a1)]

end T

/-! ### The equation for the root, and what follows from it

`c = (x + 1/x)/2`, `s = (x - 1/x)/2`, and `m` stands for `l - 1 + c`. -/

/-- The equation for `m = l - 1 + c`. -/
def Eqn (n : ℕ) (c s m : ℝ) : Prop := m * (n * c - m) = c * s * T n (s / m)

section scalar
variable {n : ℕ} {c s m : ℝ} (hn : 4 ≤ n) (hs : 0 < s) (hsc : s < c) (hm : c < m)
  (h : Eqn n c s m)
include hn hs hsc hm h

omit hn h in
lemma r_pos_lt : 0 < s / m ∧ s / m < 1 :=
  ⟨div_pos hs (by linarith), by rw [div_lt_one (by linarith)]; linarith⟩

lemma m_bounds : (n - 1) * c < m ∧ m < n * c := by
  obtain ⟨r0, r1⟩ := r_pos_lt hs hsc hm
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have t0 := T_pos r0 r1 (n := n) (by omega)
  have t1 := T_lt_one r0 r1 n
  unfold Eqn at h
  have hc : 0 < c := by linarith
  have b0 : 0 < c * s * T n (s / m) := by positivity
  have b1 : c * s * T n (s / m) < c * c := by
    have : s * T n (s / m) < c := by nlinarith
    nlinarith
  have hm0 : 0 < m := by linarith
  constructor
  · by_contra hh
    push Not at hh
    nlinarith [mul_nonneg (sub_nonneg.2 hm.le) (sub_nonneg.2 hh), mul_pos hc hc]
  · rw [← h] at b0
    linarith [(pos_iff_pos_of_mul_pos b0).1 hm0]

/-- A sharper lower bound: `m > n c - c/(n-1)`. -/
lemma m_lower : (n * c - m) * (n - 1) < c := by
  obtain ⟨r0, r1⟩ := r_pos_lt hs hsc hm
  obtain ⟨b1, b2⟩ := m_bounds hn hs hsc hm h
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have t1 := T_lt_one r0 r1 n
  have t0 := T_nonneg r0 r1 n
  unfold Eqn at h
  have hc : 0 < c := by linarith
  have : c * s * T n (s / m) < c * c := by
    have : s * T n (s / m) < c := by nlinarith
    nlinarith
  have e : (n * c - m) * ((n - 1) * c) < c * c := by nlinarith [sub_pos.2 b2]
  nlinarith

/-- `l - 1 > a - s^2/a` with `a = (n-1) c`. -/
lemma lower : (n - 1) * c - s ^ 2 / ((n - 1) * c) < m - c := by
  obtain ⟨r0, r1⟩ := r_pos_lt hs hsc hm
  obtain ⟨b1, b2⟩ := m_bounds hn hs hsc hm h
  have b3 := m_lower hn hs hsc hm h
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c := by linarith
  have hm0 : 0 < m := by linarith
  have ha : 0 < (n - 1) * c := by nlinarith
  have tl := T_le r0 r1 n
  unfold Eqn at h
  -- `m^2 (n c - m) ≤ c n s^2`
  have e1 : m ^ 2 * (n * c - m) ≤ c * n * s ^ 2 := by
    have : c * s * T n (s / m) * m ≤ c * s * (n * (s / m)) * m := by gcongr
    have e : c * s * (n * (s / m)) * m = c * n * s ^ 2 := by field_simp
    nlinarith
  -- `m^2 > n (n-1) c^2`
  have e2 : n * ((n - 1) * c) * c < m ^ 2 := by
    have : n * c - c / (n - 1) < m := by
      have : n * c - m < c / (n - 1) := by rw [lt_div_iff₀ (by linarith)]; exact b3
      linarith
    have f : c / (n - 1) ≤ c / 3 := by gcongr; linarith
    have : n * c - c / 3 < m := by linarith
    have g : (n * c - c / 3) ^ 2 < m ^ 2 := by
      apply pow_lt_pow_left₀ this (by nlinarith) (by norm_num)
    nlinarith [mul_pos hc hc]
  have e3 : ((n - 1) * c) * (n * c - m) < s ^ 2 := by
    by_contra hh
    push Not at hh
    have p : 0 < n * c - m := by linarith
    have : n * ((n - 1) * c) * c * (n * c - m) < m ^ 2 * (n * c - m) :=
      mul_lt_mul_of_pos_right e2 p
    have : c * n * s ^ 2 ≤ c * n * (((n - 1) * c) * (n * c - m)) := by gcongr
    nlinarith
  have : n * c - m < s ^ 2 / ((n - 1) * c) := by
    rw [lt_div_iff₀ ha]; linarith
  linarith

/-- `(l - 1)^2 < a^2 - s^2` with `a = (n-1) c`. -/
lemma upper : (m - c) ^ 2 < ((n - 1) * c) ^ 2 - s ^ 2 := by
  obtain ⟨r0, r1⟩ := r_pos_lt hs hsc hm
  obtain ⟨b1, b2⟩ := m_bounds hn hs hsc hm h
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c := by linarith
  have hm0 : 0 < m := by linarith
  have tl := le_T r0 r1 n
  have t0 := T_pos r0 r1 (n := n) (by omega)
  unfold Eqn at h
  set t := T n (s / m)
  -- the lower bound for `t` without fractions
  have e1 : n * s * m ≤ t * (m ^ 2 + (n ^ 2 - 1) * c ^ 2 / 3) := by
    have f : n * (s / m) * m ^ 2 ≤ t * (1 + (n ^ 2 - 1) * (s / m) ^ 2 / 3) * m ^ 2 := by gcongr
    have f1 : n * (s / m) * m ^ 2 = n * s * m := by field_simp
    have f2 : t * (1 + (n ^ 2 - 1) * (s / m) ^ 2 / 3) * m ^ 2
        = t * (m ^ 2 + (n ^ 2 - 1) * s ^ 2 / 3) := by field_simp
    rw [f1, f2] at f
    refine f.trans ?_
    have : 0 ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
    have : s ^ 2 ≤ c ^ 2 := by nlinarith
    gcongr
  -- the polynomial inequality
  have e2 : m ^ 2 + (n ^ 2 - 1) * c ^ 2 / 3 < n * (c * (m + (n - 2) * c)) := by
    nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 b2), mul_pos hc hc,
      mul_nonneg (sub_nonneg.2 hn') (mul_pos hc hc).le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hn') (sub_nonneg.2 hn')) (mul_pos hc hc).le,
      mul_pos hc (sub_pos.2 b1)]
  have e3 : s * m < t * (c * (m + (n - 2) * c)) := by
    have := mul_lt_mul_of_pos_left e2 t0
    have : n * (s * m) < n * (t * (c * (m + (n - 2) * c))) := by nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  -- `(a - (m-c)) (a + (m-c)) > s^2`
  have e4 : m * s ^ 2 < m * ((n * c - m) * (m + (n - 2) * c)) := by
    have : s * (s * m) < s * (t * (c * (m + (n - 2) * c))) := by gcongr
    have e : m * ((n * c - m) * (m + (n - 2) * c)) = c * s * t * (m + (n - 2) * c) := by
      rw [← h]; ring
    rw [e]; nlinarith
  have := lt_of_mul_lt_mul_left e4 hm0.le
  nlinarith

end scalar

/-- `W = r T(r)` grows at most `n` times as fast as `r^2`. -/
lemma W_diff {N r r' t t' : ℝ} (r0 : 0 < r) (hh : r ≤ r') (tl : t ≤ N * r)
    (u2 : t' * r ≤ t * r') : r' * t' - r * t ≤ N * (r' ^ 2 - r ^ 2) := by
  have : r * (r' * t' - r * t) ≤ r * (N * (r' ^ 2 - r ^ 2)) := by
    have a1 : r' * (t' * r) ≤ r' * (t * r') := mul_le_mul_of_nonneg_left u2 (by linarith)
    have a2 : (r' ^ 2 - r ^ 2) * t ≤ (r' ^ 2 - r ^ 2) * (N * r) := by
      apply mul_le_mul_of_nonneg_left tl; nlinarith
    nlinarith
  exact le_of_mul_le_mul_left this r0

/-- `r (n - r T(r))` grows with `r`. -/
lemma X_mono {N r r' t t' : ℝ} (hn' : 4 ≤ N) (r0 : 0 < r) (hh : r ≤ r') (q' : r' * (N - 1) < 1)
    (tl : t ≤ N * r) (u2 : t' * r ≤ t * r') (t1' : t' < 1) :
    r * (N - r * t) ≤ r' * (N - r' * t') := by
  have w := W_diff r0 hh tl u2
  have k2 : r' < 1 / 3 := by nlinarith
  have k3 : N * r' ≤ 4 / 3 := by nlinarith
  have k5 : r' * t' < 1 / 3 := by nlinarith
  have k4 : N * (r' + r) * r ≤ 8 / 9 := by
    have : N * (r' + r) ≤ 8 / 3 := by nlinarith
    nlinarith
  have w2 : r * (r' * t' - r * t) ≤ r * (N * (r' ^ 2 - r ^ 2)) := mul_le_mul_of_nonneg_left w r0.le
  have w3 : (r' - r) * (N * (r' + r) * r) ≤ (r' - r) * (8 / 9) :=
    mul_le_mul_of_nonneg_left k4 (by linarith)
  have w4 : (r' - r) * (r' * t') ≤ (r' - r) * (1 / 3) :=
    mul_le_mul_of_nonneg_left k5.le (by linarith)
  have w5 : (r' - r) * 4 ≤ (r' - r) * N := mul_le_mul_of_nonneg_left hn' (by linarith)
  nlinarith

/-- The comparison of the squares. -/
lemma sq_compare {N r r' W W' : ℝ} (hn' : 4 ≤ N) (r0 : 0 < r) (rr : r < r')
    (w : W' - W ≤ N * (r' ^ 2 - r ^ 2)) (w0 : W ≤ W') (wu : W' < 1) :
    (N - 1 - W) ^ 2 * (1 - (r' * (N - W')) ^ 2) < (N - 1 - W') ^ 2 * (1 - (r * (N - W)) ^ 2) := by
  have d : 0 < r' ^ 2 - r ^ 2 := by nlinarith
  have A : 2 < N - 1 - W := by linarith
  have A' : 2 < N - 1 - W' := by linarith
  have g1 : (N - 1 - W') * (N - W) ≤ (N - 1 - W) * (N - W') := by nlinarith
  have g2 : ((N - 1 - W') * (N - W)) ^ 2 ≤ ((N - 1 - W) * (N - W')) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) g1 2
  have g3 : 2 * N < (N - 1 - W) * (N - W') ^ 2 := by
    have h1 : (N - 1) ^ 2 ≤ (N - W') ^ 2 := by nlinarith
    have h2 : 2 * (N - W') ^ 2 ≤ (N - 1 - W) * (N - W') ^ 2 :=
      mul_le_mul_of_nonneg_right A.le (sq_nonneg _)
    nlinarith
  have g4 : (N - 1 - W) ^ 2 - (N - 1 - W') ^ 2 ≤ N * (r' ^ 2 - r ^ 2) * (2 * (N - 1 - W)) := by
    have : (N - 1 - W) ^ 2 - (N - 1 - W') ^ 2 = (W' - W) * ((N - 1 - W) + (N - 1 - W')) := by ring
    rw [this]
    apply mul_le_mul w (by linarith) (by linarith) (mul_nonneg (by linarith) d.le)
  have g5 := mul_lt_mul_of_pos_left g3 (mul_pos d (show 0 < N - 1 - W by linarith))
  have g6 : r ^ 2 * ((N - 1 - W') * (N - W)) ^ 2 ≤ r ^ 2 * ((N - 1 - W) * (N - W')) ^ 2 :=
    mul_le_mul_of_nonneg_left g2 (sq_nonneg _)
  linear_combination g4 + g5 + g6

/-- From the squares back to `m - c`. -/
lemma of_squares {N c m c' m' X X' W W' : ℝ} (hc : 0 < c) (hc' : 0 < c') (hm' : c' < m')
    (E : m = c * (N - W)) (E' : m' = c' * (N - W')) (C : c ^ 2 * (1 - X ^ 2) = 1)
    (C' : c' ^ 2 * (1 - X' ^ 2) = 1)
    (F : (N - 1 - W) ^ 2 * (1 - X' ^ 2) < (N - 1 - W') ^ 2 * (1 - X ^ 2)) :
    m - c < m' - c' := by
  have v : m - c = c * (N - 1 - W) := by linear_combination E
  have v' : m' - c' = c' * (N - 1 - W') := by linear_combination E'
  have := mul_lt_mul_of_pos_left F (show 0 < c ^ 2 * c' ^ 2 by positivity)
  have G : (m - c) ^ 2 < (m' - c') ^ 2 := by
    rw [v, v']
    calc _ = (c * (N - 1 - W)) ^ 2 * (c' ^ 2 * (1 - X' ^ 2)) := by rw [C', mul_one]
      _ = c ^ 2 * c' ^ 2 * ((N - 1 - W) ^ 2 * (1 - X' ^ 2)) := by ring
      _ < _ := this
      _ = (c' * (N - 1 - W')) ^ 2 * (c ^ 2 * (1 - X ^ 2)) := by ring
      _ = _ := by rw [C, mul_one]
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith) G

/-- The root grows with `x`: two solutions for the same `n`. The hypothesis `hx` says that `s/c` grows. -/
lemma scalar_mono {n : ℕ} (hn : 4 ≤ n) {c s m c' s' m' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h1 : c ^ 2 - s ^ 2 = 1) (h1' : c' ^ 2 - s' ^ 2 = 1) (hc : 0 < c) (hc' : 0 < c')
    (hm : c < m) (hm' : c' < m') (h : Eqn n c s m) (h' : Eqn n c' s' m')
    (hx : s / c < s' / c') : m - c < m' - c' := by
  have hsc : s < c := by nlinarith
  have hsc' : s' < c' := by nlinarith
  obtain ⟨r0, r1⟩ := r_pos_lt hs hsc hm
  obtain ⟨r0', r1'⟩ := r_pos_lt hs' hsc' hm'
  have b := (m_bounds hn hs hsc hm h).1
  have b' := (m_bounds hn hs' hsc' hm' h').1
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have m0 : 0 < m := by linarith
  have m0' : 0 < m' := by linarith
  -- everything in terms of `r = s/m` and `W = r T(r)`
  have E : m = c * (n - s / m * T n (s / m)) := by
    unfold Eqn at h; field_simp; field_simp at h; linarith
  have E' : m' = c' * (n - s' / m' * T n (s' / m')) := by
    unfold Eqn at h'; field_simp; field_simp at h'; linarith
  have S : s = s / m * m := by field_simp
  have S' : s' = s' / m' * m' := by field_simp
  -- `r < 1/(n-1)`
  have q : s / m * (n - 1) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one m0]; nlinarith
  have q' : s' / m' * (n - 1) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one m0']; nlinarith
  have t0 := T_nonneg r0 r1 n
  have t0' := T_nonneg r0' r1' n
  have t1 := T_lt_one r0 r1 n
  have t1' := T_lt_one r0' r1' n
  have tl := T_le r0 r1 n
  have tl' := T_le r0' r1' n
  have mr := fun h => T_mono_ratio r0 r1 n (r' := s' / m') h r1'
  have mr' := fun h => T_mono_ratio r0' r1' n (r' := s / m) h r1
  have X : s / c = s / m * (n - s / m * T n (s / m)) := by
    rw [div_eq_iff hc.ne']; linear_combination S + s / m * E
  have X' : s' / c' = s' / m' * (n - s' / m' * T n (s' / m')) := by
    rw [div_eq_iff hc'.ne']; linear_combination S' + s' / m' * E'
  rw [X, X'] at hx
  have C : c ^ 2 * (1 - (s / m * (n - s / m * T n (s / m))) ^ 2) = 1 := by
    rw [← X, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')]; exact h1
  have C' : c' ^ 2 * (1 - (s' / m' * (n - s' / m' * T n (s' / m'))) ^ 2) = 1 := by
    rw [← X', div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hc'.ne')]; exact h1'
  generalize s / m = r at *
  generalize s' / m' = r' at *
  generalize T n r = t at *
  generalize T n r' = t' at *
  generalize (n : ℝ) = N at *
  have rr : r < r' := by
    by_contra hh
    push Not at hh
    exact absurd (X_mono hn' r0' hh q tl' (mr' hh).2 t1) (not_le.2 hx)
  obtain ⟨u1, u2⟩ := mr rr.le
  have w := W_diff r0 rr.le tl u2
  have w0 : r * t ≤ r' * t' := mul_le_mul rr.le u1 t0 r0'.le
  have wu : r' * t' < 1 := by nlinarith
  exact of_squares hc hc' hm' E E' C C' (sq_compare hn' r0 rr w w0 wu)

/-! ### Perron roots of positive matrices: what is needed here -/

section perron
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
include hA

/-- An eigenvalue with a positive eigenvector bounds the modulus of every complex eigenvalue. -/
theorem IsPerron.norm_le {l : ℝ} (h : IsPerron A l) {z : ℂ} {u : Fin n → ℂ} (hu : u ≠ 0)
    (hz : (A.map (algebraMap ℝ ℂ)).mulVec u = z • u) : ‖z‖ ≤ l := by
  obtain ⟨v, hv, e⟩ := h
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => ‖u i‖ / v i) ⟨k, mem_univ k⟩
  set t := ‖u i‖ / v i with ht
  have hb : ∀ j, ‖u j‖ ≤ t * v j := fun j => (div_le_iff₀ (hv j)).1 (hi j (mem_univ j))
  have tpos : 0 < t := (div_pos (norm_pos_iff.2 hk) (hv k)).trans_le (hi k (mem_univ k))
  have ei : ‖u i‖ = t * v i := by rw [ht, div_mul_cancel₀ _ (hv i).ne']
  have h1 : ‖z‖ * ‖u i‖ ≤ ∑ j, A i j * ‖u j‖ := by
    rw [← norm_mul]
    have : z * u i = ∑ j, (A i j : ℂ) * u j := by
      have := congrFun hz i
      simpa [Matrix.mulVec, dotProduct] using this.symm
    rw [this]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i j).le]
  have h2 : ∑ j, A i j * ‖u j‖ ≤ t * (l * v i) := by
    have : l * v i = ∑ j, A i j * v j := by
      have := congrFun e i
      simpa [Matrix.mulVec, dotProduct] using this.symm
    rw [this, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hb j) (hA i j).le
    linarith
  rw [ei] at h1
  have : ‖z‖ * (t * v i) ≤ l * (t * v i) := by linarith
  exact le_of_mul_le_mul_right this (mul_pos tpos (hv i))

/-- There is at most one eigenvalue with a positive eigenvector. -/
theorem IsPerron.unique [NeZero n] {l l' : ℝ} (h : IsPerron A l) (h' : IsPerron A l') : l = l' := by
  have aux : ∀ {l l' : ℝ}, IsPerron A l → IsPerron A l' → l ≤ l' := by
    intro l l' h h'
    obtain ⟨v, hv, e⟩ := h
    have := h'.norm_le hA (z := (l : ℂ)) (u := fun i => (v i : ℂ))
      (Function.ne_iff.2 ⟨0, by simpa using (hv 0).ne'⟩) (by
        ext i
        have := congrArg (algebraMap ℝ ℂ) (congrFun e i)
        simpa [Matrix.mulVec, dotProduct] using this)
    rw [Complex.norm_real] at this
    exact (le_abs_self l).trans this
  exact le_antisymm (aux h h') (aux h' h)

end perron

lemma LPC_pos {x : ℝ} (hx : 0 < x) {n : ℕ} (i j : Fin n) : 0 < LPC x n i j := by
  unfold LPC
  split_ifs <;> positivity

/-! ### The explicit eigenvector -/

/-- Two neighbouring rows: their sum is constant but for two places. -/
lemma two_rows {x : ℝ} {n : ℕ} {i i' : Fin n} (h : (i' : ℕ) = i + 1) (j : Fin n) :
    LPC x n i j + LPC x n i' j =
      (x + 1 / x) + (if j = i then 1 - x else 0) + (if j = i' then 1 - 1 / x else 0) := by
  unfold LPC
  simp only [Fin.ext_iff, Fin.lt_def, h, Nat.odd_iff]
  split_ifs <;> first | omega | ring

/-- The first and the last row, for even `n`. -/
lemma corner {x : ℝ} {n : ℕ} (hn : Even n) {i i' : Fin n} (h : (i : ℕ) = 0) (h' : (i' : ℕ) + 1 = n)
    (j : Fin n) :
    LPC x n i j - LPC x n i' j =
      (if j = i then 1 - 1 / x else 0) + (if j = i' then x - 1 else 0) := by
  have := j.2
  rw [Nat.even_iff] at hn
  unfold LPC
  simp only [Fin.ext_iff, Fin.lt_def, h, Nat.odd_iff]
  split_ifs <;> first | omega | ring

/-- The eigenvector: `v_i = 1 + (q - 1)/(1 + q^n) (-q)^i`. -/
def vec (n : ℕ) (q : ℝ) (i : ℕ) : ℝ := 1 + (q - 1) / (1 + q ^ n) * (-q) ^ i

lemma vec_pos {n : ℕ} {q : ℝ} (hq : 1 < q) {i : ℕ} (hi : i < n) : 0 < vec n q i := by
  have h0 : 0 < q := by linarith
  have a : 0 < 1 + q ^ n := by positivity
  have b : q ^ i * (q - 1) < 1 + q ^ n := by
    have : q ^ (i + 1) ≤ q ^ n := pow_le_pow_right₀ hq.le hi
    have : 0 < q ^ i := by positivity
    rw [pow_succ] at *
    linarith
  have c : (q - 1) / (1 + q ^ n) * q ^ i < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one a]; linarith
  have d : 0 ≤ (q - 1) / (1 + q ^ n) * q ^ i :=
    mul_nonneg (div_nonneg (by linarith) a.le) (by positivity)
  unfold vec
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_pow]; linarith
  · rw [h.neg_pow]; linarith

lemma vec_sum {n : ℕ} (hn : Even n) {q : ℝ} (hq : 1 < q) :
    ∑ i : Fin n, vec n q i = n - (q - 1) / (q + 1) * ((q ^ n - 1) / (q ^ n + 1)) := by
  have g : (∑ i ∈ range n, (-q) ^ i) = -(q ^ n - 1) / (q + 1) := by
    rw [geom_sum_eq (by linarith), hn.neg_pow]
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [Fin.sum_univ_eq_sum_range (fun i => vec n q i)]
  unfold vec
  rw [sum_add_distrib, ← mul_sum, g]
  have : 0 < q ^ n := by positivity
  have : q + 1 ≠ 0 := by linarith
  simp
  field_simp
  ring

lemma T_q (n : ℕ) {q : ℝ} (hq : 1 < q) : T n ((q - 1) / (q + 1)) = (q ^ n - 1) / (q ^ n + 1) := by
  have h : q + 1 ≠ 0 := by linarith
  have a : 1 + (q - 1) / (q + 1) = q * (2 / (q + 1)) := by field_simp; ring
  have b : 1 - (q - 1) / (q + 1) = 2 / (q + 1) := by field_simp; ring
  have c : (2 / (q + 1)) ^ n ≠ 0 := pow_ne_zero _ (div_ne_zero two_ne_zero h)
  rw [T, a, b, mul_pow, ← sub_one_mul, ← add_one_mul, mul_div_mul_right _ _ c]

/-- Every solution of the equation gives a positive eigenvector. -/
theorem isPerron_of_eqn {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : Even n) (h0 : n ≠ 0) {m : ℝ}
    (hm : (x + 1 / x) / 2 < m) (h : Eqn n ((x + 1 / x) / 2) ((x - 1 / x) / 2) m) :
    IsPerron (LPC x n) (m - (x + 1 / x) / 2 + 1) := by
  have x0 : 0 < x := by linarith
  have ix : 0 < 1 / x := by positivity
  have ix1 : 1 / x < 1 := by rw [div_lt_one x0]; exact hx
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / x := ⟨_, rfl⟩
  rw [← hy] at hm h ix ix1
  have hms : 0 < m - (x - y) / 2 := by linarith
  set q := (m + (x - y) / 2) / (m - (x - y) / 2) with hq
  have q1 : 1 < q := by rw [hq, one_lt_div hms]; linarith
  have hqm : q * (m - (x - y) / 2) = m + (x - y) / 2 := div_mul_cancel₀ _ hms.ne'
  have rho : (x - y) / 2 / m = (q - 1) / (q + 1) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; linarith
  -- the sum of the entries of the eigenvector is `m/c`
  have V : (x + y) * ∑ i : Fin n, vec n q i = 2 * m := by
    rw [vec_sum hn q1, ← T_q n q1, ← rho]
    unfold Eqn at h
    have m0 : m ≠ 0 := by linarith
    generalize T n ((x - y) / 2 / m) = t at *
    have : m * ((x + y) * (n - (x - y) / 2 / m * t)) = m * (2 * m) := by
      have k : (x - y) / 2 / m * m = (x - y) / 2 := div_mul_cancel₀ _ m0
      linear_combination 2 * h - (x + y) * t * k
    exact mul_left_cancel₀ m0 this
  refine ⟨fun i => vec n q i, fun i => vec_pos q1 i.2, ?_⟩
  -- the residual
  set e : Fin n → ℝ := fun i =>
    ∑ j, LPC x n i j * vec n q j - (m - (x + y) / 2 + 1) * vec n q i with he
  have e1 : ∀ i i' : Fin n, (i' : ℕ) = i + 1 → e i' = -e i := by
    intro i i' hi
    have s : ∑ j, LPC x n i j * vec n q j + ∑ j, LPC x n i' j * vec n q j
        = (x + y) * ∑ j : Fin n, vec n q j + (1 - x) * vec n q i + (1 - y) * vec n q i' := by
      rw [← sum_add_distrib, mul_sum]
      simp_rw [← add_mul, two_rows hi, ← hy, add_mul, sum_add_distrib, ite_mul, zero_mul]
      simp
    have r : vec n q i' = 1 - q * (vec n q i - 1) := by
      unfold vec; rw [hi, pow_succ]; ring
    rw [V] at s
    simp only [he]
    have : (m + (x - y) / 2) * vec n q i + (m - (x - y) / 2) * vec n q i' = 2 * m := by
      rw [r]; linear_combination (1 - vec n q i) * hqm
    linear_combination s - this
  have e2 : ∀ k (hk : k < n), e ⟨k, hk⟩ = (-1) ^ k * e ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [e1 ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, ih, pow_succ]; ring
  have e3 : e ⟨0, by omega⟩ = 0 := by
    have a := e2 (n - 1) (by omega)
    have o : Odd (n - 1) := Nat.Even.sub_odd (by omega) hn odd_one
    rw [o.neg_one_pow] at a
    have s : ∑ j, LPC x n ⟨0, by omega⟩ j * vec n q j - ∑ j, LPC x n ⟨n - 1, by omega⟩ j * vec n q j
        = (1 - y) * vec n q 0 + (x - 1) * vec n q (n - 1) := by
      rw [← sum_sub_distrib]
      simp_rw [← sub_mul, corner hn (i := ⟨0, by omega⟩) (i' := ⟨n - 1, by omega⟩) rfl
        (by simp only; omega), ← hy, add_mul, sum_add_distrib, ite_mul, zero_mul]
      simp
    -- `v_0 = q v_(n-1)`
    have r : vec n q 0 = q * vec n q (n - 1) := by
      have : 0 < q ^ n := by positivity
      have p : q * q ^ (n - 1) = q ^ n := by rw [← pow_succ']; congr 1; omega
      unfold vec
      rw [o.neg_pow, pow_zero]
      field_simp
      linear_combination (q - 1) * p
    have : (m - (x - y) / 2) * vec n q 0 = (m + (x - y) / 2) * vec n q (n - 1) := by
      rw [r]; linear_combination vec n q (n - 1) * hqm
    simp only [he] at a ⊢
    linarith
  ext i
  have := e2 i i.2
  rw [e3, mul_zero] at this
  simp only [he] at this
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hy]
  linarith

/-- The equation has a solution. -/
lemma exists_eqn {n : ℕ} (hn : 4 ≤ n) {c s : ℝ} (hs : 0 < s) (hsc : s < c) :
    ∃ m, c < m ∧ Eqn n c s m := by
  have hc : 0 < c := by linarith
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have r : ∀ m, c < m → 0 < s / m ∧ s / m < 1 := fun m hm => r_pos_lt hs hsc hm
  have k : c < (n - 1) * c := by nlinarith
  have k' : (n - 1) * c ≤ n * c := by nlinarith
  have cont : ContinuousOn (fun m => c * s * T n (s / m) - m * (n * c - m))
      (Set.Icc ((n - 1) * c) (n * c)) := by
    have d : ∀ m ∈ Set.Icc ((n - 1) * c) (n * c), m ≠ 0 := fun m hm => by linarith [hm.1]
    have e : ∀ m ∈ Set.Icc ((n - 1) * c) (n * c), (1 + s / m) ^ n + (1 - s / m) ^ n ≠ 0 := by
      intro m hm
      obtain ⟨a, b⟩ := r m (by linarith [hm.1])
      have := pow_pos (show 0 < 1 - s / m by linarith) n
      have := pow_pos (show 0 < 1 + s / m by linarith) n
      linarith
    unfold T
    fun_prop (disch := assumption)
  have a1 : c * s * T n (s / ((n - 1) * c)) - (n - 1) * c * (n * c - (n - 1) * c) ≤ 0 := by
    obtain ⟨a, b⟩ := r _ k
    have t0 := T_nonneg a b n
    have t1 := T_lt_one a b n
    have : s * T n (s / ((n - 1) * c)) ≤ c := by nlinarith
    nlinarith [mul_pos hc hc]
  have a2 : 0 ≤ c * s * T n (s / (n * c)) - n * c * (n * c - n * c) := by
    obtain ⟨a, b⟩ := r (n * c) (by linarith)
    have := T_nonneg a b n
    rw [sub_self, mul_zero, sub_zero]; positivity
  obtain ⟨m, hm, e⟩ := intermediate_value_Icc k' cont ⟨a1, a2⟩
  exact ⟨m, by linarith [hm.1], by unfold Eqn; simp only at e; linarith⟩

/-! ### The theorems -/

lemma cs {x : ℝ} (hx : 1 < x) : 0 < (x - 1 / x) / 2 ∧ (x - 1 / x) / 2 < (x + 1 / x) / 2 ∧
    ((x + 1 / x) / 2) ^ 2 - ((x - 1 / x) / 2) ^ 2 = 1 := by
  have x0 : 0 < x := by linarith
  have ix : 0 < 1 / x := by positivity
  have ix1 : 1 / x < 1 := by rw [div_lt_one x0]; exact hx
  refine ⟨by linarith, by linarith, ?_⟩
  field_simp; ring

/-- For even `n ≥ 4` and `x > 1` there is exactly one eigenvalue with a positive eigenvector. -/
theorem existsUnique_perron {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) :
    ∃! l, IsPerron (LPC x n) l := by
  obtain ⟨hs, hsc, -⟩ := cs hx
  obtain ⟨m, hm, e⟩ := exists_eqn h4 hs hsc
  have : NeZero n := ⟨by omega⟩
  have p := isPerron_of_eqn hx hn (by omega) hm e
  exact ⟨_, p, fun l hl => hl.unique (LPC_pos (by linarith)) p⟩

/-- The equation for the Perron root `l`: with `c = (x + 1/x)/2`, `s = (x - 1/x)/2`, `m = l - 1 + c`,
`m (n c - m) = c s T n (s/m)`. -/
theorem perron_eqn {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) {l : ℝ}
    (h : IsPerron (LPC x n) l) : (x + 1 / x) / 2 < l - 1 + (x + 1 / x) / 2 ∧
      Eqn n ((x + 1 / x) / 2) ((x - 1 / x) / 2) (l - 1 + (x + 1 / x) / 2) := by
  obtain ⟨hs, hsc, -⟩ := cs hx
  obtain ⟨m, hm, e⟩ := exists_eqn h4 hs hsc
  have : NeZero n := ⟨by omega⟩
  have := h.unique (LPC_pos (by linarith)) (isPerron_of_eqn hx hn (by omega) hm e)
  have : l - 1 + (x + 1 / x) / 2 = m := by rw [this]; ring
  rw [this]; exact ⟨hm, e⟩

/-- (13) of the paper. -/
def rad (x : ℝ) (n : ℕ) : ℝ := n / 2 * (x + 1 / x) - x

/-- (13) of the paper. -/
def Rad (x : ℝ) (n : ℕ) : ℝ := n / 2 * (x + 1 / x) - 1 / x

/-- **Hypothesis 6, the bounds (17), strictly**: `1 + H(r, R) < l < 1 + G(r, R)`, with the harmonic mean
`H = 2 r R/(r + R)` and the geometric mean `G = √(r R)`. -/
theorem hypothesis6_bounds {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) {l : ℝ}
    (h : IsPerron (LPC x n) l) :
    1 + 2 * rad x n * Rad x n / (rad x n + Rad x n) < l ∧ l < 1 + √(rad x n * Rad x n) := by
  obtain ⟨hs, hsc, -⟩ := cs hx
  obtain ⟨hm, e⟩ := perron_eqn hx hn h4 h
  have lo := lower h4 hs hsc hm e
  have up := upper h4 hs hsc hm e
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast h4
  unfold rad Rad
  generalize 1 / x = y at *
  have ha : 0 < (n - 1) * ((x + y) / 2) := by nlinarith
  constructor
  · have : 2 * (n / 2 * (x + y) - x) * (n / 2 * (x + y) - y) /
        (n / 2 * (x + y) - x + (n / 2 * (x + y) - y))
        = (n - 1) * ((x + y) / 2) - ((x - y) / 2) ^ 2 / ((n - 1) * ((x + y) / 2)) := by
      have e : n / 2 * (x + y) - x + (n / 2 * (x + y) - y) = 2 * ((n - 1) * ((x + y) / 2)) := by ring
      have k := div_mul_cancel₀ (((x - y) / 2) ^ 2) ha.ne'
      rw [e, div_eq_iff (by positivity)]
      linear_combination 2 * k
    rw [this]; linarith
  · have : l - 1 < √((n / 2 * (x + y) - x) * (n / 2 * (x + y) - y)) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith
    linarith

/-- **Hypothesis 6, increasing in `x`.** -/
theorem hypothesis6_mono_x {x x' : ℝ} (hx : 1 < x) (hxx : x < x') {n : ℕ} (hn : Even n) (h4 : 4 ≤ n)
    {l l' : ℝ} (h : IsPerron (LPC x n) l) (h' : IsPerron (LPC x' n) l') : l < l' := by
  have hx' := hx.trans hxx
  obtain ⟨hs, hsc, k⟩ := cs hx
  obtain ⟨hs', hsc', k'⟩ := cs hx'
  obtain ⟨hm, e⟩ := perron_eqn hx hn h4 h
  obtain ⟨hm', e'⟩ := perron_eqn hx' hn h4 h'
  have : (x - 1 / x) / 2 / ((x + 1 / x) / 2) < (x' - 1 / x') / 2 / ((x' + 1 / x') / 2) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have i : 1 / x' < 1 / x := one_div_lt_one_div_of_lt (by linarith) hxx
    have : 0 < 1 / x' := by have : 0 < x' := by linarith
                            positivity
    nlinarith
  have := scalar_mono h4 hs hs' k k' (by linarith) (by linarith) hm hm' e e' this
  linarith

/-- **Hypothesis 6, increasing in `n`.** -/
theorem hypothesis6_mono_n {x : ℝ} (hx : 1 < x) {n n' : ℕ} (hn : Even n) (hn' : Even n')
    (h4 : 4 ≤ n) (hnn : n < n') {l l' : ℝ} (h : IsPerron (LPC x n) l)
    (h' : IsPerron (LPC x n') l') : l < l' := by
  obtain ⟨hs, hsc, k⟩ := cs hx
  obtain ⟨hm, e⟩ := perron_eqn hx hn h4 h
  obtain ⟨hm', e'⟩ := perron_eqn hx hn' (by omega) h'
  have a := (m_bounds h4 hs hsc hm e).2
  have b := (m_bounds (by omega) hs hsc hm' e').1
  have : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hnn
  have : (n : ℝ) * ((x + 1 / x) / 2) ≤ (n' - 1) * ((x + 1 / x) / 2) := by
    apply mul_le_mul_of_nonneg_right <;> linarith
  linarith

/-- The Perron root is the largest modulus of an eigenvalue. -/
theorem perron_largest {x : ℝ} (hx : 1 < x) {n : ℕ} {l : ℝ} (h : IsPerron (LPC x n) l) {z : ℂ}
    {u : Fin n → ℂ} (hu : u ≠ 0)
    (hz : ((LPC x n).map (algebraMap ℝ ℂ)).mulVec u = z • u) : ‖z‖ ≤ l :=
  h.norm_le (LPC_pos (by linarith)) hu hz

/-- The matrix for `n = 4` and `x = 2`, written out. -/
example : LPC 2 4 = !![1, 2, 1/2, 2; 1/2, 1, 2, 1/2; 2, 1/2, 1, 2; 1/2, 2, 1/2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LPC, Fin.lt_def, Nat.odd_iff]

end

end LayerCake

#print axioms LayerCake.T_eq_tanh
#print axioms LayerCake.isPerron_of_eqn
#print axioms LayerCake.existsUnique_perron
#print axioms LayerCake.perron_eqn
#print axioms LayerCake.hypothesis6_bounds
#print axioms LayerCake.hypothesis6_mono_x
#print axioms LayerCake.hypothesis6_mono_n
#print axioms LayerCake.perron_largest
