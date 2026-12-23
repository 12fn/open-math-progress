import Mathlib

/-!
# The endemic equilibrium of the model with waning immunity and vaccination

The model is (4.7) of M. El Khalifi and T. Britton, *Extending susceptible-infectious-recovered-
susceptible epidemics to allow for gradual waning of immunity*, J. R. Soc. Interface 20 (2023)
20230042. Conjecture 4.3 there: for `k > 2` steps of waning there is a unique endemic equilibrium
if and only if the effective reproduction number is above 1.

* Definitions to read: `IsEquilibrium`, `IsEndemic`, `Bk`, `Ak`, `sHat`, `rHat`, `Reta` (Part 2).
* Theorems to read: `endemic_unique`, `endemic_exists_iff`, `endemic_equilibrium`,
  `conjecture_4_3` (Part 3).

The proof follows `PROOF.md`. `S`, `A`, `V`, `D`, `q`, `F` are the letters used there.
-/

open Finset

namespace WaningVaccination

/-! ## Part 1: a chain with a constant outside force `x` of infection

Classes `0, …, k`, class `k` is the fully susceptible one. `C j` is the rate from class `j - 1` to
class `j`, `e j` the vaccination rate and `w j` the susceptibility of class `j`. -/

/-- Total rate out of class `j`. -/
def q (μ : ℝ) (C e w : ℕ → ℝ) (x : ℝ) (j : ℕ) : ℝ := μ + e j + C (j + 1) + x * w j

/-- `D 0 = 1 / q 0` and `D (j+1) = C (j+1) * D j / q (j+1)`. -/
noncomputable def D (μ : ℝ) (C e w : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 1 / q μ C e w x 0
  | j + 1 => C (j + 1) * D μ C e w x j / q μ C e w x (j + 1)

/-- The assumptions on the rates of the chain. -/
structure Rates (k : ℕ) (μ : ℝ) (C e w : ℕ → ℝ) : Prop where
  hk : 1 ≤ k
  hμ : 0 < μ
  hC : ∀ j, 1 ≤ j → j ≤ k → 0 < C j
  hCk : C (k + 1) = 0
  he : ∀ j, j ≤ k → 0 ≤ e j
  he0 : e 0 = 0
  hw : ∀ j, j ≤ k → 0 ≤ w j
  hwk : w k = 1
  hmono : ∀ i j, i ≤ j → j ≤ k → w i ≤ w j

section chain

variable {k : ℕ} {μ : ℝ} {C e w : ℕ → ℝ}

theorem Rates.C_nonneg (h : Rates k μ C e w) {j : ℕ} (hj : j ≤ k) : 0 ≤ C (j + 1) := by
  rcases Nat.lt_or_ge j k with h1 | h1
  · exact (h.hC (j + 1) (by omega) (by omega)).le
  · have : j = k := by omega
    rw [this, h.hCk]

theorem Rates.q_pos (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : j ≤ k) :
    0 < q μ C e w x j := by
  have h1 := h.hμ
  have h2 := h.he j hj
  have h3 := h.C_nonneg hj
  have h4 := mul_nonneg hx (h.hw j hj)
  unfold q; linarith

theorem Rates.D_pos (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) :
    ∀ j, j ≤ k → 0 < D μ C e w x j
  | 0, hj => by
      have := h.q_pos hx hj
      simp only [D]; positivity
  | j + 1, hj => by
      have h1 := h.q_pos hx hj
      have h2 := h.D_pos hx j (by omega)
      have h3 := h.hC (j + 1) (by omega) hj
      simp only [D]; positivity

theorem Rates.q_mul_D_zero (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) :
    q μ C e w x 0 * D μ C e w x 0 = 1 := by
  have := (h.q_pos hx (Nat.zero_le k)).ne'
  simp only [D]; field_simp

theorem Rates.q_mul_D_succ (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : j + 1 ≤ k) :
    q μ C e w x (j + 1) * D μ C e w x (j + 1) = C (j + 1) * D μ C e w x j := by
  have := (h.q_pos hx hj).ne'
  simp only [D]; field_simp

/-- The telescoping sum, up to class `m`. -/
theorem Rates.telescope (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) :
    ∀ m, m ≤ k → ∑ j ∈ range (m + 1), (μ + e j + x * w j) * D μ C e w x j
      = 1 - C (m + 1) * D μ C e w x m
  | 0, _ => by
      have := h.q_mul_D_zero hx
      rw [sum_range_one]
      unfold q at this
      linarith
  | m + 1, hm => by
      rw [sum_range_succ, h.telescope hx m (by omega)]
      have := h.q_mul_D_succ hx hm
      unfold q at this
      linarith

/-- `S`, `A`, `V`: the sums of `D j`, of `w j * D j` and of `e j * D j`. -/
noncomputable def S (k : ℕ) (μ : ℝ) (C e w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), D μ C e w x j
noncomputable def A (k : ℕ) (μ : ℝ) (C e w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), w j * D μ C e w x j
noncomputable def V (k : ℕ) (μ : ℝ) (C e w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (k + 1), e j * D μ C e w x j

/-- Fact 1a: `μ S + V + x A = 1`. -/
theorem Rates.sum_eq_one (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) :
    μ * S k μ C e w x + V k μ C e w x + x * A k μ C e w x = 1 := by
  have := h.telescope hx k le_rfl
  rw [h.hCk, zero_mul, sub_zero] at this
  rw [← this, S, V, A, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem Rates.S_pos (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) : 0 < S k μ C e w x :=
  sum_pos (fun j hj => h.D_pos hx j (by simpa [Nat.lt_succ_iff] using hj)) ⟨0, by simp⟩

theorem Rates.A_nonneg (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A k μ C e w x :=
  sum_nonneg fun j hj => by
    have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    exact mul_nonneg (h.hw j hj') (h.D_pos hx j hj').le

theorem Rates.V_nonneg (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ V k μ C e w x :=
  sum_nonneg fun j hj => by
    have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    exact mul_nonneg (h.he j hj') (h.D_pos hx j hj').le

theorem Rates.A_le_S (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) :
    A k μ C e w x ≤ S k μ C e w x :=
  sum_le_sum fun j hj => by
    have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    have h1 := h.D_pos hx j hj'
    have h2 := h.hmono j k hj' le_rfl
    rw [h.hwk] at h2
    nlinarith

theorem Rates.q_le (h : Rates k μ C e w) {x y : ℝ} (hxy : x ≤ y) {j : ℕ} (hj : j ≤ k) :
    q μ C e w x j ≤ q μ C e w y j := by
  have := mul_le_mul_of_nonneg_right hxy (h.hw j hj)
  unfold q; linarith

/-- Fact 1b: every `D j` is non-increasing in the force of infection. -/
theorem Rates.D_anti (h : Rates k μ C e w) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∀ j, j ≤ k → D μ C e w y j ≤ D μ C e w x j
  | 0, hj => by
      simp only [D]
      exact one_div_le_one_div_of_le (h.q_pos hx hj) (h.q_le hxy hj)
  | j + 1, hj => by
      have ih := h.D_anti hx hxy j (by omega)
      have hC := h.hC (j + 1) (by omega) hj
      have hD := h.D_pos hx j (by omega)
      simp only [D]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ih hC.le) (h.q_pos hx hj)
        (h.q_le hxy hj)

/-- Fact 1c: the last one, `D k`, strictly decreases. -/
theorem Rates.D_strict (h : Rates k μ C e w) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    D μ C e w y k < D μ C e w x k := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := h.hk; omega⟩
  have hq : q μ C e w x k < q μ C e w y k := by unfold q; rw [h.hwk]; linarith
  have h1 := h.q_mul_D_succ hx (j := m) (by omega)
  have h2 := h.q_mul_D_succ (hx.trans hxy.le) (j := m) (by omega)
  rw [← hm] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left (h.D_anti hx hxy.le m (by omega))
    (h.hC k h.hk le_rfl).le
  have h4 := h.D_pos (hx.trans hxy.le) k le_rfl
  have h5 := h.q_pos hx le_rfl
  by_contra hcon
  push Not at hcon
  nlinarith

theorem Rates.S_strict (h : Rates k μ C e w) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    S k μ C e w y < S k μ C e w x :=
  sum_lt_sum (fun j hj => h.D_anti hx hxy.le j (by simpa [Nat.lt_succ_iff] using hj))
    ⟨k, by simp, h.D_strict hx hxy⟩

theorem Rates.V_anti (h : Rates k μ C e w) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    V k μ C e w y ≤ V k μ C e w x :=
  sum_le_sum fun j hj => by
    have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    exact mul_le_mul_of_nonneg_left (h.D_anti hx hxy j hj') (h.he j hj')

/-- Fact 2a: the quotient `D j (y) / D j (x)` does not increase with the class `j`. -/
theorem Rates.ratio (h : Rates k μ C e w) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {i : ℕ} :
    ∀ j, i ≤ j → j ≤ k →
      D μ C e w y j * D μ C e w x i ≤ D μ C e w y i * D μ C e w x j := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; rfl
  | succ j hij ih =>
      intro hj
      have ih := ih (by omega)
      have hy := hx.trans hxy
      have hC := h.hC (j + 1) (by omega) hj
      have hqx := h.q_pos hx hj
      have hqy := h.q_pos hy hj
      have hi := h.D_pos hy i (by omega)
      have hjx := h.D_pos hx j (by omega)
      have e1 : D μ C e w y (j + 1) * D μ C e w x i
          = C (j + 1) * (D μ C e w y j * D μ C e w x i) / q μ C e w y (j + 1) := by
        simp only [D]; ring
      have e2 : D μ C e w y i * D μ C e w x (j + 1)
          = C (j + 1) * (D μ C e w y i * D μ C e w x j) / q μ C e w x (j + 1) := by
        simp only [D]; ring
      rw [e1, e2]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ih hC.le) hqx (h.q_le hxy hj)

/-- Fact 2 (Chebyshev's sum inequality): the mean susceptibility `A / S` does not increase. -/
theorem Rates.mean_anti (h : Rates k μ C e w) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    A k μ C e w y * S k μ C e w x ≤ A k μ C e w x * S k μ C e w y := by
  set d := D μ C e w x with hd
  set d' := D μ C e w y with hd'
  have key : ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1),
      (w i - w j) * (d' i * d j - d' j * d i) ≤ 0 := by
    refine sum_nonpos fun i hi => sum_nonpos fun j hj => ?_
    have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    rcases le_total i j with hij | hij
    · have h1 := h.hmono i j hij hj'
      have h2 := h.ratio hx hxy j hij hj'
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have h1 := h.hmono j i hij hi'
      have h2 := h.ratio hx hxy i hij hi'
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have expand : ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1),
      (w i - w j) * (d' i * d j - d' j * d i)
      = 2 * (A k μ C e w y * S k μ C e w x) - 2 * (A k μ C e w x * S k μ C e w y) := by
    have e1 : ∀ i j, (w i - w j) * (d' i * d j - d' j * d i)
        = (w i * d' i) * d j + d' i * -(w j * d j) + (w i * d i) * (-d' j)
          + d i * (w j * d' j) := by intros; ring
    simp only [e1, sum_add_distrib, ← sum_mul_sum, sum_neg_distrib]
    simp only [A, S, ← hd, ← hd']
    ring
  linarith

/-- The mean susceptibility seen by the infection, when the infected share is `x F / K`. -/
noncomputable def F (k : ℕ) (μ : ℝ) (C e w : ℕ → ℝ) (K x : ℝ) : ℝ :=
  (A k μ C e w x / S k μ C e w x
    + (1 - A k μ C e w x / S k μ C e w x) * (μ / (μ + e k + x)))
    / (1 + x * (A k μ C e w x / S k μ C e w x) / K)

theorem Rates.B_mem (h : Rates k μ C e w) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ A k μ C e w x / S k μ C e w x ∧ A k μ C e w x / S k μ C e w x ≤ 1 :=
  ⟨div_nonneg (h.A_nonneg hx) (h.S_pos hx).le,
    (div_le_one (h.S_pos hx)).2 (h.A_le_S hx)⟩

/-- `x B(x)` strictly increases. -/
theorem Rates.xB_strict (h : Rates k μ C e w) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    x * (A k μ C e w x / S k μ C e w x) < y * (A k μ C e w y / S k μ C e w y) := by
  have hy := hx.trans hxy.le
  have hS := h.S_pos hx
  have hS' := h.S_pos hy
  have e1 : ∀ z, 0 ≤ z → z * (A k μ C e w z / S k μ C e w z)
      = (1 - V k μ C e w z) / S k μ C e w z - μ := by
    intro z hz
    have := (h.S_pos hz).ne'
    have h1 := h.sum_eq_one hz
    field_simp
    linarith
  rw [e1 x hx, e1 y hy]
  have h1 := h.sum_eq_one hx
  have h2 := mul_pos h.hμ hS
  have h3 := mul_nonneg hx (h.A_nonneg hx)
  have : (1 - V k μ C e w x) / S k μ C e w x < (1 - V k μ C e w y) / S k μ C e w y :=
    div_lt_div₀' (by linarith [h.V_anti hx hxy.le]) (h.S_strict hx hxy)
      (by linarith [h.V_anti hx hxy.le]) hS'
  linarith

/-- The heart of the proof: `F` strictly decreases. -/
theorem Rates.F_strictAnti (h : Rates k μ C e w) {K : ℝ} (hK : 0 < K) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) : F k μ C e w K y < F k μ C e w K x := by
  have hy := hx.trans hxy.le
  obtain ⟨b0, b1⟩ := h.B_mem hx
  obtain ⟨b0', b1'⟩ := h.B_mem hy
  have hB : A k μ C e w y / S k μ C e w y ≤ A k μ C e w x / S k μ C e w x :=
    (div_le_div_iff₀ (h.S_pos hy) (h.S_pos hx)).2 (h.mean_anti hx hxy.le)
  have hxB := h.xB_strict hx hxy
  have hek := h.he k le_rfl
  have hμ := h.hμ
  have g0' : 0 < μ / (μ + e k + y) := by positivity
  have g1 : μ / (μ + e k + x) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have gg : μ / (μ + e k + y) ≤ μ / (μ + e k + x) :=
    div_le_div_of_nonneg_left hμ.le (by positivity) (by linarith)
  unfold F
  set B := A k μ C e w x / S k μ C e w x
  set B' := A k μ C e w y / S k μ C e w y
  set g := μ / (μ + e k + x)
  set g' := μ / (μ + e k + y)
  have hden : 1 + x * B / K < 1 + y * B' / K := by
    have := div_lt_div_of_pos_right hxB hK
    linarith
  have hden0 : 0 < 1 + x * B / K := by positivity
  have hnum : B' + (1 - B') * g' ≤ B + (1 - B) * g := by nlinarith
  have hnum0 : 0 < B + (1 - B) * g := by nlinarith
  exact (div_le_div_of_nonneg_right hnum (hden0.trans hden).le).trans_lt
    (div_lt_div_of_pos_left hnum0 hden0 hden)


/-- `X` is a stationary state of the chain with force of infection `x` and infected share `i`. -/
structure Stationary (k : ℕ) (μ : ℝ) (C e w : ℕ → ℝ) (K x i : ℝ) (X : ℕ → ℝ) : Prop where
  zero : q μ C e w x 0 * X 0 = (K - μ) * i + ∑ j ∈ range (k + 1), e j * X j
  succ : ∀ j, j + 1 ≤ k →
    q μ C e w x (j + 1) * X (j + 1) = C (j + 1) * X j + if j + 1 = k then μ else 0
  inf : x * ∑ j ∈ range (k + 1), w j * X j = K * i
  total : i + ∑ j ∈ range (k + 1), X j = 1

/-- The birth term `g`. -/
theorem Rates.g_eq (h : Rates k μ C e w) (x : ℝ) : q μ C e w x k = μ + e k + x := by
  unfold q; rw [h.hCk, h.hwk]; ring

/-- Every stationary state is `X j = u * D j`, plus `g = μ / (μ + e k + x)` in class `k`. -/
theorem Stationary.form (h : Rates k μ C e w) {K x i : ℝ} (hx : 0 ≤ x) {X : ℕ → ℝ}
    (hX : Stationary k μ C e w K x i X) : ∀ j, j ≤ k →
      X j = q μ C e w x 0 * X 0 * D μ C e w x j + if j = k then μ / (μ + e k + x) else 0
  | 0, _ => by
      have h0 := h.q_mul_D_zero hx
      have : ¬ (0 = k) := by have := h.hk; omega
      rw [if_neg this]
      linear_combination -(X 0) * h0
  | j + 1, hj => by
      have ih := hX.form h hx j (by omega)
      rw [if_neg (by omega)] at ih
      have hq := h.q_pos hx hj
      have h1 := hX.succ j hj
      have h2 := h.q_mul_D_succ hx hj
      apply mul_left_cancel₀ hq.ne'
      rw [h1]
      by_cases hjk : j + 1 = k
      · rw [if_pos hjk, if_pos hjk]
        have hq' : q μ C e w x (j + 1) = μ + e k + x := by rw [hjk]; exact h.g_eq x
        have h3 : q μ C e w x (j + 1) * (μ / (μ + e k + x)) = μ := by
          rw [← hq']; field_simp
        linear_combination C (j + 1) * ih - q μ C e w x 0 * X 0 * h2 - h3
      · rw [if_neg hjk, if_neg hjk]
        linear_combination C (j + 1) * ih - q μ C e w x 0 * X 0 * h2

theorem sum_form (a : ℕ → ℝ) (u g : ℝ) (d : ℕ → ℝ) :
    ∑ j ∈ range (k + 1), a j * (u * d j + if j = k then g else 0)
      = u * ∑ j ∈ range (k + 1), a j * d j + a k * g := by
  have : ∀ j, a j * (u * d j + if j = k then g else 0)
      = u * (a j * d j) + if j = k then a j * g else 0 := by
    intro j; split_ifs <;> ring
  simp only [this, sum_add_distrib, ← mul_sum]
  rw [sum_ite_eq' (range (k + 1)) k (fun j => a j * g)]
  simp

/-- In a stationary state the mean susceptibility is `F x`, and the state is determined. -/
theorem Stationary.eq_F (h : Rates k μ C e w) {K x i : ℝ} (hK : 0 < K) (hx : 0 ≤ x) {X : ℕ → ℝ}
    (hX : Stationary k μ C e w K x i X) :
    ∑ j ∈ range (k + 1), w j * X j = F k μ C e w K x ∧
    q μ C e w x 0 * X 0
      = (1 - μ / (μ + e k + x) - x * F k μ C e w K x / K) / S k μ C e w x := by
  set u := q μ C e w x 0 * X 0 with hu
  set g := μ / (μ + e k + x) with hg
  have hf := hX.form h hx
  have e1 : ∑ j ∈ range (k + 1), w j * X j = u * A k μ C e w x + g := by
    rw [sum_congr rfl fun j hj => by
      rw [hf j (by simpa [Nat.lt_succ_iff] using hj)], sum_form, h.hwk, one_mul]; rfl
  have e2 : ∑ j ∈ range (k + 1), X j = u * S k μ C e w x + g := by
    have := sum_form (k := k) (fun _ => 1) u g (D μ C e w x)
    simp only [one_mul] at this
    rw [S, ← this]
    exact sum_congr rfl fun j hj => hf j (by simpa [Nat.lt_succ_iff] using hj)
  have h1 := hX.inf
  have h2 := hX.total
  have hS := h.S_pos hx
  have hB0 := (h.B_mem hx).1
  rw [e2] at h2
  have e3 : ∑ j ∈ range (k + 1), w j * X j = F k μ C e w K x := by
    have hden : 0 < 1 + x * (A k μ C e w x / S k μ C e w x) / K := by positivity
    unfold F
    rw [eq_div_iff hden.ne', e1]
    rw [e1] at h1
    have h3 : i = x * (u * A k μ C e w x + g) / K := by field_simp; linarith
    rw [h3] at h2
    have h4 : u * S k μ C e w x = 1 - g - x * (u * A k μ C e w x + g) / K := by linarith
    have h5 : u * A k μ C e w x = (A k μ C e w x / S k μ C e w x) * (u * S k μ C e w x) := by
      field_simp
    linear_combination h5 + (A k μ C e w x / S k μ C e w x) * h4
  refine ⟨e3, ?_⟩
  rw [e3] at h1
  rw [eq_div_iff hS.ne']
  have : i = x * F k μ C e w K x / K := by field_simp; linarith
  linarith

/-- For every force of infection `x ≥ 0` there is a stationary state, and it is non-negative. -/
theorem Rates.exists_stationary (h : Rates k μ C e w) {K x : ℝ} (hK : μ < K) (hx : 0 ≤ x) :
    ∃ X, Stationary k μ C e w K x (x * F k μ C e w K x / K) X ∧ ∀ j, j ≤ k → 0 ≤ X j := by
  have hμ := h.hμ
  have hK0 : 0 < K := hμ.trans hK
  have hek := h.he k le_rfl
  have hS := h.S_pos hx
  have hB0 := (h.B_mem hx).1
  set g := μ / (μ + e k + x) with hg
  have hgq : g * (μ + e k + x) = μ := by rw [hg]; field_simp
  have hg0 : 0 < g := by positivity
  set f := F k μ C e w K x with hfdef
  set u := (1 - g - x * f / K) / S k μ C e w x with hu
  have huS : u * S k μ C e w x = 1 - g - x * f / K := by rw [hu]; field_simp
  have hden : 0 < 1 + x * (A k μ C e w x / S k μ C e w x) / K := by positivity
  have hF : f * (1 + x * (A k μ C e w x / S k μ C e w x) / K)
      = A k μ C e w x / S k μ C e w x + (1 - A k μ C e w x / S k μ C e w x) * g := by
    rw [hfdef]; unfold F; rw [← hg, div_mul_cancel₀ _ hden.ne']
  have huA : u * A k μ C e w x + g = f := by
    have h5 : u * A k μ C e w x = (A k μ C e w x / S k μ C e w x) * (u * S k μ C e w x) := by
      field_simp
    linear_combination h5 + (A k μ C e w x / S k μ C e w x) * huS - hF
  have hu0 : 0 ≤ u := by
    refine div_nonneg ?_ hS.le
    have e1 : (1 - g - x * f / K) * (1 + x * (A k μ C e w x / S k μ C e w x) / K)
        = 1 - g * (1 + x / K) := by linear_combination -(x / K) * hF
    have e2 : g * (1 + x / K) ≤ 1 := by
      have : g * (1 + x / K) = μ * (1 + x / K) / (μ + e k + x) := by rw [hg]; ring
      rw [this, div_le_one (by positivity)]
      have : μ * (x / K) ≤ x := by
        rw [mul_div_assoc', div_le_iff₀ hK0]; nlinarith
      linarith
    by_contra hcon
    push Not at hcon
    nlinarith
  refine ⟨fun j => u * D μ C e w x j + if j = k then g else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have h0 := h.q_mul_D_zero hx
    have hk0 : ¬ (0 = k) := by have := h.hk; omega
    have h1 := h.sum_eq_one hx
    rw [sum_form, if_neg hk0]
    change _ = _ + (u * V k μ C e w x + _)
    have h2 : x * f / K * K = x * f := by field_simp
    linear_combination u * h0 - u * h1 + μ * huS + x * huA - hgq - h2
  · intro j hj
    have h2 := h.q_mul_D_succ hx hj
    have hjk' : ¬ (j = k) := by omega
    simp only [if_neg hjk']
    by_cases hjk : j + 1 = k
    · rw [if_pos hjk, if_pos hjk]
      have hq' : q μ C e w x (j + 1) = μ + e k + x := by rw [hjk]; exact h.g_eq x
      rw [hq'] at h2 ⊢
      linear_combination u * h2 + hgq
    · rw [if_neg hjk, if_neg hjk]
      linear_combination u * h2
  · rw [sum_form, h.hwk, one_mul]
    change x * (u * A k μ C e w x + g) = _
    rw [huA]; field_simp
  · have := sum_form (k := k) (fun _ => 1) u g (D μ C e w x)
    simp only [one_mul] at this
    rw [this]
    change _ + (u * S k μ C e w x + g) = 1
    linarith
  · intro j hj
    have := h.D_pos hx j hj
    have h3 : (0 : ℝ) ≤ if j = k then g else 0 := by split_ifs <;> [exact hg0.le; exact le_rfl]
    positivity

theorem Rates.D_cont (h : Rates k μ C e w) :
    ∀ j, j ≤ k → ContinuousOn (fun x => D μ C e w x j) (Set.Ici 0)
  | 0, hj => by
      simp only [D]
      refine continuousOn_const.div ?_ fun x hx => (h.q_pos hx hj).ne'
      unfold q; fun_prop
  | j + 1, hj => by
      simp only [D]
      refine (continuousOn_const.mul (h.D_cont j (by omega))).div ?_
        fun x hx => (h.q_pos hx hj).ne'
      unfold q; fun_prop

theorem Rates.F_cont (h : Rates k μ C e w) {K : ℝ} (hK : 0 < K) :
    ContinuousOn (F k μ C e w K) (Set.Ici 0) := by
  have hS : ContinuousOn (S k μ C e w) (Set.Ici 0) := by
    unfold S
    exact continuousOn_finsetSum _ fun j hj =>
      h.D_cont j (by simpa [Nat.lt_succ_iff] using hj)
  have hA : ContinuousOn (A k μ C e w) (Set.Ici 0) := by
    unfold A
    exact continuousOn_finsetSum _ fun j hj =>
      continuousOn_const.mul (h.D_cont j (by simpa [Nat.lt_succ_iff] using hj))
  have hB : ContinuousOn (fun x => A k μ C e w x / S k μ C e w x) (Set.Ici 0) :=
    hA.div hS fun x hx => (h.S_pos hx).ne'
  have hek := h.he k le_rfl
  have hμ := h.hμ
  have hg : ContinuousOn (fun x : ℝ => μ / (μ + e k + x)) (Set.Ici 0) :=
    continuousOn_const.div (by fun_prop) fun x (hx : 0 ≤ x) => by positivity
  unfold F
  refine (hB.add ((continuousOn_const.sub hB).mul hg)).div
    (continuousOn_const.add ((continuousOn_id.mul hB).div_const K)) fun x hx => ?_
  have h0 := (h.B_mem (x := x) hx).1
  have hx' : 0 ≤ x := hx
  have : 0 < 1 + x * (A k μ C e w x / S k μ C e w x) / K := by positivity
  exact this.ne'

theorem Rates.F_pos (h : Rates k μ C e w) {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) :
    0 < F k μ C e w K x := by
  obtain ⟨b0, b1⟩ := h.B_mem hx
  have hek := h.he k le_rfl
  have hμ := h.hμ
  have g0 : 0 < μ / (μ + e k + x) := by positivity
  have g1 : μ / (μ + e k + x) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  unfold F
  have : 0 < A k μ C e w x / S k μ C e w x
    + (1 - A k μ C e w x / S k μ C e w x) * (μ / (μ + e k + x)) := by nlinarith
  positivity

/-- `x F(x) ≤ K`: the infected share is at most 1. -/
theorem Rates.F_le (h : Rates k μ C e w) {K x : ℝ} (hK : μ < K) (hx : 0 ≤ x) :
    x * F k μ C e w K x ≤ K := by
  have hK0 : 0 < K := h.hμ.trans hK
  obtain ⟨X, hX, hX0⟩ := h.exists_stationary hK hx
  have h1 := hX.total
  have h2 : 0 ≤ ∑ j ∈ range (k + 1), X j :=
    sum_nonneg fun j hj => hX0 j (by simpa [Nat.lt_succ_iff] using hj)
  have h3 : x * F k μ C e w K x / K ≤ 1 := by linarith
  rwa [div_le_one hK0] at h3

end chain

/-! ## Part 2: the model of El Khalifi and Britton, equations (4.7) -/

/-- Equations (4.7) of the paper with all derivatives set to zero. `s` is the fully susceptible
share, `i` the infected share, `r 0, …, r (k-1)` the shares with some immunity. `c j` is the waning
rate from step `j - 1` to step `j` (the last step `c k` leads to `s`), `ηs` and `η j` are the
vaccination rates of `s` and of `r j`, and `σ j` is the susceptibility of `r j` (`j / k` in the
paper). Only `c 1, …, c k` and `η j, σ j` for `1 ≤ j < k` occur. There are only `k` classes `r j`;
the last clause sets the unused entries of the sequence `r` to zero. -/
structure IsEquilibrium (k : ℕ) (β γ μ ηs : ℝ) (c η σ : ℕ → ℝ) (s i : ℝ) (r : ℕ → ℝ) : Prop where
  s_eq : 0 = μ - β * s * i + c k * r (k - 1) - μ * s - ηs * s
  i_eq : 0 = β * s * i + β * ∑ j ∈ Ico 1 k, σ j * r j * i - (γ + μ) * i
  r0_eq : 0 = ηs * s + γ * i - (c 1 + μ) * r 0 + ∑ j ∈ Ico 1 k, η j * r j
  r_eq : ∀ j ∈ Ico 1 k,
    0 = c j * r (j - 1) - β * σ j * r j * i - (c (j + 1) + μ) * r j - η j * r j
  s_nonneg : 0 ≤ s
  i_nonneg : 0 ≤ i
  r_nonneg : ∀ j < k, 0 ≤ r j
  total : s + i + ∑ j ∈ range k, r j = 1
  unused : ∀ j, k ≤ j → r j = 0

/-- An endemic equilibrium: the infected share is positive. -/
def IsEndemic (k : ℕ) (β γ μ ηs : ℝ) (c η σ : ℕ → ℝ) (s i : ℝ) (r : ℕ → ℝ) : Prop :=
  IsEquilibrium k β γ μ ηs c η σ s i r ∧ 0 < i

/-- `B_j` of the paper, after (4.10). -/
noncomputable def Bk (μ : ℝ) (c η : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∏ l ∈ Ico 1 (j + 1), c l / (μ + c (l + 1) + η l)

/-- `A_k` of the paper, after (4.10). -/
noncomputable def Ak (k : ℕ) (μ : ℝ) (c η : ℕ → ℝ) : ℝ :=
  (μ + c 1 - ∑ j ∈ Ico 1 k, η j * Bk μ c η j)⁻¹

/-- (4.8): the susceptible share of the disease-free equilibrium. -/
noncomputable def sHat (k : ℕ) (μ ηs : ℝ) (c η : ℕ → ℝ) : ℝ :=
  μ / (μ + ηs - ηs * c k * Ak k μ c η * Bk μ c η (k - 1))

/-- (4.9): the share of `r j`, `1 ≤ j < k`, in the disease-free equilibrium. -/
noncomputable def rHat (k : ℕ) (μ ηs : ℝ) (c η : ℕ → ℝ) (j : ℕ) : ℝ :=
  ηs * sHat k μ ηs c η * Ak k μ c η * Bk μ c η j

/-- (4.11): the effective reproduction number, with `R0 = β / (γ + μ)`. -/
noncomputable def Reta (k : ℕ) (β γ μ ηs : ℝ) (c η σ : ℕ → ℝ) : ℝ :=
  β / (γ + μ) * (sHat k μ ηs c η + ∑ j ∈ Ico 1 k, σ j * rHat k μ ηs c η j)

/-! ### Translation to the chain -/

def Cx (k : ℕ) (c : ℕ → ℝ) (j : ℕ) : ℝ := if j ≤ k then c j else 0
def ex (k : ℕ) (ηs : ℝ) (η : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = k then ηs else η j
def wx (k : ℕ) (σ : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else if j = k then 1 else σ j
def Xx (k : ℕ) (s : ℝ) (r : ℕ → ℝ) (j : ℕ) : ℝ := if j = k then s else r j

section model

variable {k : ℕ} {β γ μ ηs : ℝ} {c η σ : ℕ → ℝ}

theorem rates (hk : 1 ≤ k) (hμ : 0 < μ) (hc : ∀ j, 1 ≤ j → j ≤ k → 0 < c j) (hηs : 0 ≤ ηs)
    (hη : ∀ j, 1 ≤ j → j < k → 0 ≤ η j) (hσ0 : ∀ j, 1 ≤ j → j < k → 0 ≤ σ j)
    (hσ1 : ∀ j, 1 ≤ j → j < k → σ j ≤ 1)
    (hσ : ∀ i j, 1 ≤ i → i ≤ j → j < k → σ i ≤ σ j) :
    Rates k μ (Cx k c) (ex k ηs η) (wx k σ) where
  hk := hk
  hμ := hμ
  hC j h1 h2 := by simp only [Cx, if_pos h2]; exact hc j h1 h2
  hCk := by simp [Cx]
  he j hj := by
    unfold ex; split_ifs with h1 h2
    · exact le_rfl
    · exact hηs
    · exact hη j (by omega) (by omega)
  he0 := by simp [ex]
  hw j hj := by
    unfold wx; split_ifs with h1 h2
    · exact le_rfl
    · exact zero_le_one
    · exact hσ0 j (by omega) (by omega)
  hwk := by have : k ≠ 0 := by omega
            simp [wx, this]
  hmono i j hij hj := by
    unfold wx; split_ifs with h1 h2 h3 h4 h5 h6
    · exact le_rfl
    · exact zero_le_one
    · exact hσ0 j (by omega) (by omega)
    · omega
    · exact le_rfl
    · omega
    · omega
    · exact hσ1 i (by omega) (by omega)
    · exact hσ i j (by omega) hij (by omega)

theorem split_sum (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ j ∈ range (k + 1), f j = f 0 + ∑ j ∈ Ico 1 k, f j + f k := by
  rw [sum_range_succ, sum_range_eq_add_Ico _ (by omega)]

theorem sum_ex (hk : 1 ≤ k) (s : ℝ) (r : ℕ → ℝ) :
    ∑ j ∈ range (k + 1), ex k ηs η j * Xx k s r j = ∑ j ∈ Ico 1 k, η j * r j + ηs * s := by
  have hk0 : k ≠ 0 := by omega
  rw [split_sum hk]
  have : ∑ j ∈ Ico 1 k, ex k ηs η j * Xx k s r j = ∑ j ∈ Ico 1 k, η j * r j :=
    sum_congr rfl fun j hj => by
      rw [mem_Ico] at hj
      have h1 : j ≠ 0 := by omega
      have h2 : j ≠ k := by omega
      simp [ex, Xx, h1, h2]
  rw [this]; simp [ex, Xx, hk0]

theorem sum_wx (hk : 1 ≤ k) (s : ℝ) (r : ℕ → ℝ) :
    ∑ j ∈ range (k + 1), wx k σ j * Xx k s r j = ∑ j ∈ Ico 1 k, σ j * r j + s := by
  have hk0 : k ≠ 0 := by omega
  rw [split_sum hk]
  have : ∑ j ∈ Ico 1 k, wx k σ j * Xx k s r j = ∑ j ∈ Ico 1 k, σ j * r j :=
    sum_congr rfl fun j hj => by
      rw [mem_Ico] at hj
      have h1 : j ≠ 0 := by omega
      have h2 : j ≠ k := by omega
      simp [wx, Xx, h1, h2]
  rw [this]; simp [wx, Xx, hk0]

theorem sum_Xx (s : ℝ) (r : ℕ → ℝ) :
    ∑ j ∈ range (k + 1), Xx k s r j = ∑ j ∈ range k, r j + s := by
  rw [sum_range_succ]
  have : ∑ j ∈ range k, Xx k s r j = ∑ j ∈ range k, r j :=
    sum_congr rfl fun j hj => by
      rw [mem_range] at hj
      have h2 : j ≠ k := by omega
      simp [Xx, h2]
  rw [this]; simp [Xx]

/-- The equations of the model are the equations of the chain with force of infection `β i`. -/
theorem equilibrium_iff (hk : 1 ≤ k) (s i : ℝ) (r : ℕ → ℝ) :
    IsEquilibrium k β γ μ ηs c η σ s i r ↔
      Stationary k μ (Cx k c) (ex k ηs η) (wx k σ) (γ + μ) (β * i) i (Xx k s r) ∧
      0 ≤ s ∧ 0 ≤ i ∧ (∀ j < k, 0 ≤ r j) ∧ ∀ j, k ≤ j → r j = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hk0' : (0 : ℕ) ≠ k := by omega
  have q0 : q μ (Cx k c) (ex k ηs η) (wx k σ) (β * i) 0 = μ + c 1 := by
    simp [q, ex, wx, Cx, hk]
  have qj : ∀ j, 1 ≤ j → j < k → q μ (Cx k c) (ex k ηs η) (wx k σ) (β * i) j
      = μ + η j + c (j + 1) + β * i * σ j := by
    intro j h1 h2
    have h3 : j ≠ 0 := by omega
    have h4 : j ≠ k := by omega
    have h5 : j + 1 ≤ k := by omega
    simp [q, ex, wx, Cx, h3, h4, h5]
  have qk : q μ (Cx k c) (ex k ηs η) (wx k σ) (β * i) k = μ + ηs + β * i := by
    simp [q, ex, wx, Cx, hk0]
  have X0 : Xx k s r 0 = r 0 := by simp [Xx, hk0']
  have Xk : Xx k s r k = s := by simp [Xx]
  have Xj : ∀ j, j < k → Xx k s r j = r j := by
    intro j hj
    have : j ≠ k := by omega
    simp [Xx, this]
  have inf : ∑ j ∈ Ico 1 k, σ j * r j * i = (∑ j ∈ Ico 1 k, σ j * r j) * i := by
    rw [sum_mul]
  constructor
  · intro H
    refine ⟨⟨?_, ?_, ?_, ?_⟩, H.s_nonneg, H.i_nonneg, H.r_nonneg, H.unused⟩
    · rw [q0, X0, sum_ex hk]; linear_combination H.r0_eq
    · intro j hj
      have hC : Cx k c (j + 1) = c (j + 1) := by simp [Cx, hj]
      rw [hC, Xj j (by omega)]
      by_cases hjk : j + 1 = k
      · rw [if_pos hjk]
        have := H.s_eq
        rw [← hjk] at qk Xk this ⊢
        rw [qk, Xk]
        simp only [Nat.add_sub_cancel] at this
        linear_combination this
      · rw [if_neg hjk, qj _ (by omega) (by omega), Xj _ (by omega)]
        have := H.r_eq (j + 1) (by rw [mem_Ico]; omega)
        simp only [Nat.add_sub_cancel] at this
        linear_combination this
    · rw [sum_wx hk]
      have := H.i_eq
      rw [inf] at this
      linear_combination -this
    · rw [sum_Xx]; linear_combination H.total
  · rintro ⟨H, h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, h1, h2, h3, ?_, h4⟩
    · have := H.succ (k - 1) (by omega)
      have e : k - 1 + 1 = k := by omega
      rw [e, if_pos rfl, qk, Xk, Xj _ (by omega)] at this
      simp only [Cx, le_refl, if_true] at this
      linear_combination this
    · have := H.inf
      rw [sum_wx hk] at this
      rw [inf]
      linear_combination -this
    · have := H.zero
      rw [q0, X0, sum_ex hk] at this
      linear_combination this
    · intro j hj
      rw [mem_Ico] at hj
      have := H.succ (j - 1) (by omega)
      have e : j - 1 + 1 = j := by omega
      have hjk : j ≠ k := by omega
      rw [e, if_neg hjk, qj j hj.1 hj.2, Xj j hj.2, Xj _ (by omega)] at this
      simp only [Cx, hj.2.le, if_true] at this
      linear_combination this
    · have := H.total
      rw [sum_Xx] at this
      linear_combination this

/-- A state is recovered from its extended sequence. -/
theorem Xx_inj {s s' : ℝ} {r r' : ℕ → ℝ} (h : ∀ j ≤ k, Xx k s r j = Xx k s' r' j)
    (hr : ∀ j, k ≤ j → r j = 0) (hr' : ∀ j, k ≤ j → r' j = 0) : s = s' ∧ r = r' := by
  refine ⟨by simpa [Xx] using h k le_rfl, funext fun j => ?_⟩
  rcases Nat.lt_or_ge j k with hj | hj
  · have : j ≠ k := by omega
    simpa [Xx, this] using h j hj.le
  · rw [hr j hj, hr' j hj]

/-- For `x ≥ 0` and `β i = x`, `i = x F(x) / (γ + μ)` the chain gives an equilibrium. -/
theorem exists_of_force (hk : 1 ≤ k) (hγ : 0 < γ)
    (h : Rates k μ (Cx k c) (ex k ηs η) (wx k σ)) {x i : ℝ} (hx : 0 ≤ x) (hi : 0 ≤ i)
    (hxi : β * i = x)
    (hF : i = x * F k μ (Cx k c) (ex k ηs η) (wx k σ) (γ + μ) x / (γ + μ)) :
    ∃ s r, IsEquilibrium k β γ μ ηs c η σ s i r := by
  obtain ⟨X, hX, hX0⟩ := h.exists_stationary (K := γ + μ) (by linarith) hx
  rw [← hF] at hX
  refine ⟨X k, fun j => if j < k then X j else 0, (equilibrium_iff hk _ _ _).2 ⟨?_, hX0 k le_rfl,
    hi, ?_, ?_⟩⟩
  · have e : ∀ j, j ≤ k → Xx k (X k) (fun j => if j < k then X j else 0) j = X j := by
      intro j hj
      by_cases hjk : j = k
      · simp [Xx, hjk]
      · have : j < k := by omega
        simp [Xx, hjk, this]
    have es : ∀ a : ℕ → ℝ, ∑ j ∈ range (k + 1),
        a j * Xx k (X k) (fun j => if j < k then X j else 0) j
        = ∑ j ∈ range (k + 1), a j * X j := fun a =>
      sum_congr rfl fun j hj => by rw [e j (by simpa [Nat.lt_succ_iff] using hj)]
    have es1 : ∑ j ∈ range (k + 1), Xx k (X k) (fun j => if j < k then X j else 0) j
        = ∑ j ∈ range (k + 1), X j :=
      sum_congr rfl fun j hj => by rw [e j (by simpa [Nat.lt_succ_iff] using hj)]
    rw [hxi]
    refine ⟨?_, fun j hj => ?_, ?_, ?_⟩
    · rw [es, e 0 (by omega)]; exact hX.zero
    · rw [e _ hj, e j (by omega)]; exact hX.succ j hj
    · rw [es]; exact hX.inf
    · rw [es1]; exact hX.total
  · intro j hj; simp only [if_pos hj]; exact hX0 j hj.le
  · intro j hj; simp only [if_neg (not_lt.2 hj)]

/-- Two equilibria with the same infected share are equal. -/
theorem unique_of_force (hk : 1 ≤ k) (hβ : 0 < β) (hγ : 0 < γ)
    (h : Rates k μ (Cx k c) (ex k ηs η) (wx k σ)) {s s' i : ℝ} {r r' : ℕ → ℝ}
    (H : IsEquilibrium k β γ μ ηs c η σ s i r) (H' : IsEquilibrium k β γ μ ηs c η σ s' i r') :
    s = s' ∧ r = r' := by
  have hx : 0 ≤ β * i := mul_nonneg hβ.le H.i_nonneg
  have hK : 0 < γ + μ := by linarith [h.hμ]
  have h1 := ((equilibrium_iff hk _ _ _).1 H).1
  have h1' := ((equilibrium_iff hk _ _ _).1 H').1
  refine Xx_inj (fun j hj => ?_) H.unused H'.unused
  rw [h1.form h hx j hj, h1'.form h hx j hj, (h1.eq_F h hK hx).2, (h1'.eq_F h hK hx).2]

/-! ### The printed formulas (4.8)–(4.11) -/

theorem Bk_succ (j : ℕ) :
    Bk μ c η (j + 1) = Bk μ c η j * (c (j + 1) / (μ + c (j + 1 + 1) + η (j + 1))) := by
  unfold Bk; rw [prod_Ico_succ_top (by omega)]

theorem Bk_pos (hμ : 0 < μ) (hc : ∀ j, 1 ≤ j → j ≤ k → 0 < c j)
    (hη : ∀ j, 1 ≤ j → j < k → 0 ≤ η j) {j : ℕ} (hj : j < k) : 0 < Bk μ c η j := by
  unfold Bk
  refine prod_pos fun l hl => ?_
  rw [mem_Ico] at hl
  have h1 := hc l hl.1 (by omega)
  have h2 := hc (l + 1) (by omega) (by omega)
  have h3 := hη l hl.1 (by omega)
  positivity

theorem Ak_inv (hμ : 0 < μ) (hc : ∀ j, 1 ≤ j → j ≤ k → 0 < c j)
    (hη : ∀ j, 1 ≤ j → j < k → 0 ≤ η j) :
    ∀ m, 1 ≤ m → m ≤ k → μ + c 1 - ∑ j ∈ Ico 1 m, η j * Bk μ c η j
      = μ * ∑ j ∈ range m, Bk μ c η j + c m * Bk μ c η (m - 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simp [Bk]
  | succ m hm ih =>
      intro hmk
      have ih := ih (by omega)
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have h2 := hc (n + 1 + 1) (by omega) (by omega)
      have h3 := hη (n + 1) hm (by omega)
      have hB := Bk_succ (μ := μ) (c := c) (η := η) n
      have hB' : Bk μ c η (n + 1) * (μ + c (n + 1 + 1) + η (n + 1)) = Bk μ c η n * c (n + 1) := by
        rw [hB]; field_simp
      rw [sum_Ico_succ_top hm, sum_range_succ _ (n + 1)]
      simp only [Nat.add_sub_cancel] at ih ⊢
      linear_combination ih - hB'

/-- Every disease-free equilibrium is given by the formulas (4.8) and (4.9). -/
theorem disease_free_formula (hk : 1 ≤ k) (hμ : 0 < μ) (hc : ∀ j, 1 ≤ j → j ≤ k → 0 < c j)
    (hη : ∀ j, 1 ≤ j → j < k → 0 ≤ η j) {s : ℝ} {r : ℕ → ℝ}
    (H : IsEquilibrium k β γ μ ηs c η σ s 0 r) :
    s = sHat k μ ηs c η ∧ ∀ j, 1 ≤ j → j < k → r j = rHat k μ ηs c η j := by
  have hr : ∀ j, j < k → r j = Bk μ c η j * r 0 := by
    intro j
    induction j with
    | zero => intro _; simp [Bk]
    | succ j ih =>
        intro hj
        have h1 := H.r_eq (j + 1) (by rw [mem_Ico]; omega)
        have h2 := hc (j + 1 + 1) (by omega) (by omega)
        have h3 := hη (j + 1) (by omega) hj
        have hq : 0 < μ + c (j + 1 + 1) + η (j + 1) := by positivity
        simp only [Nat.add_sub_cancel, ih (by omega)] at h1
        rw [Bk_succ]
        field_simp
        linarith
  have hP : 0 < μ + c 1 - ∑ j ∈ Ico 1 k, η j * Bk μ c η j := by
    rw [Ak_inv hμ hc hη k hk le_rfl]
    have h1 : 0 ≤ ∑ j ∈ range k, Bk μ c η j :=
      sum_nonneg fun j hj => (Bk_pos hμ hc hη (by simpa using hj)).le
    have h2 := hc k hk le_rfl
    have h3 := Bk_pos hμ hc hη (show k - 1 < k by omega)
    positivity
  have h0 : r 0 = ηs * s * Ak k μ c η := by
    have h1 := H.r0_eq
    have h2 : ∑ j ∈ Ico 1 k, η j * r j = (∑ j ∈ Ico 1 k, η j * Bk μ c η j) * r 0 := by
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [hr j (mem_Ico.1 hj).2]; ring
    rw [h2] at h1
    unfold Ak
    rw [eq_mul_inv_iff_mul_eq₀ hP.ne']
    linarith
  have hs : s = sHat k μ ηs c η := by
    have h1 := H.s_eq
    rw [hr (k - 1) (by omega), h0] at h1
    have h2 : s * (μ + ηs - ηs * c k * Ak k μ c η * Bk μ c η (k - 1)) = μ := by linarith
    have h3 : μ + ηs - ηs * c k * Ak k μ c η * Bk μ c η (k - 1) ≠ 0 := by
      intro h; rw [h, mul_zero] at h2; exact hμ.ne h2
    unfold sHat
    rw [eq_div_iff h3, h2]
  refine ⟨hs, fun j _ hj => ?_⟩
  rw [hr j hj, h0, rHat, ← hs]; ring

/-! ## Part 3: the theorems -/

/-- There is exactly one disease-free equilibrium. -/
theorem disease_free_unique (hk : 1 ≤ k) (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hc : ∀ j, 1 ≤ j → j ≤ k → 0 < c j) (hηs : 0 ≤ ηs) (hη : ∀ j, 1 ≤ j → j < k → 0 ≤ η j)
    (hσ0 : ∀ j, 1 ≤ j → j < k → 0 ≤ σ j) (hσ1 : ∀ j, 1 ≤ j → j < k → σ j ≤ 1)
    (hσ : ∀ i j, 1 ≤ i → i ≤ j → j < k → σ i ≤ σ j) :
    ∃! p : ℝ × (ℕ → ℝ), IsEquilibrium k β γ μ ηs c η σ p.1 0 p.2 := by
  have h := rates hk hμ hc hηs hη hσ0 hσ1 hσ
  obtain ⟨s, r, H⟩ := exists_of_force (β := β) (i := 0) hk hγ h le_rfl le_rfl (mul_zero β)
    (by simp)
  refine ⟨(s, r), H, ?_⟩
  rintro ⟨s', r'⟩ H'
  obtain ⟨h1, h2⟩ := unique_of_force hk hβ hγ h H' H
  simp only at h1 h2
  rw [h1, h2]

/-- **At most one endemic equilibrium**, for any vaccination rates `≥ 0`, any waning rates `> 0`
and any non-decreasing susceptibilities. -/
theorem endemic_unique (hk : 1 ≤ k) (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hc : ∀ j, 1 ≤ j → j ≤ k → 0 < c j) (hηs : 0 ≤ ηs) (hη : ∀ j, 1 ≤ j → j < k → 0 ≤ η j)
    (hσ0 : ∀ j, 1 ≤ j → j < k → 0 ≤ σ j) (hσ1 : ∀ j, 1 ≤ j → j < k → σ j ≤ 1)
    (hσ : ∀ i j, 1 ≤ i → i ≤ j → j < k → σ i ≤ σ j)
    {s i s' i' : ℝ} {r r' : ℕ → ℝ} (H : IsEndemic k β γ μ ηs c η σ s i r)
    (H' : IsEndemic k β γ μ ηs c η σ s' i' r') : s = s' ∧ i = i' ∧ r = r' := by
  have h := rates hk hμ hc hηs hη hσ0 hσ1 hσ
  have hK : 0 < γ + μ := by linarith
  have key : ∀ {s i : ℝ} {r : ℕ → ℝ}, IsEndemic k β γ μ ηs c η σ s i r →
      F k μ (Cx k c) (ex k ηs η) (wx k σ) (γ + μ) (β * i) = (γ + μ) / β := by
    intro s i r H
    have h1 := ((equilibrium_iff hk _ _ _).1 H.1).1
    have h2 := (h1.eq_F h hK (mul_pos hβ H.2).le).1
    have h3 := h1.inf
    rw [h2] at h3
    have := H.2.ne'
    rw [eq_div_iff hβ.ne']
    apply mul_left_cancel₀ this
    linarith
  have hi : i = i' := by
    have h1 := (key H).trans (key H').symm
    have p1 := mul_pos hβ H.2
    have p2 := mul_pos hβ H'.2
    rcases lt_trichotomy (β * i) (β * i') with hlt | heq | hgt
    · have := h.F_strictAnti hK p1.le hlt; linarith
    · exact mul_left_cancel₀ hβ.ne' heq
    · have := h.F_strictAnti hK p2.le hgt; linarith
  subst hi
  obtain ⟨h1, h2⟩ := unique_of_force hk hβ hγ h H.1 H'.1
  exact ⟨h1, rfl, h2⟩

/-- `Reta` is `R0` times the value of `F` at force of infection 0. -/
theorem Reta_eq (hk : 1 ≤ k) (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hc : ∀ j, 1 ≤ j → j ≤ k → 0 < c j) (hηs : 0 ≤ ηs) (hη : ∀ j, 1 ≤ j → j < k → 0 ≤ η j)
    (hσ0 : ∀ j, 1 ≤ j → j < k → 0 ≤ σ j) (hσ1 : ∀ j, 1 ≤ j → j < k → σ j ≤ 1)
    (hσ : ∀ i j, 1 ≤ i → i ≤ j → j < k → σ i ≤ σ j) :
    Reta k β γ μ ηs c η σ
      = β / (γ + μ) * F k μ (Cx k c) (ex k ηs η) (wx k σ) (γ + μ) 0 := by
  have h := rates hk hμ hc hηs hη hσ0 hσ1 hσ
  have hK : 0 < γ + μ := by linarith
  obtain ⟨⟨s, r⟩, H, -⟩ := disease_free_unique hk hβ hγ hμ hc hηs hη hσ0 hσ1 hσ
  simp only at H
  have h1 := ((equilibrium_iff hk _ _ _).1 H).1
  rw [mul_zero] at h1
  have h2 := (h1.eq_F h hK le_rfl).1
  rw [sum_wx hk] at h2
  obtain ⟨h3, h4⟩ := disease_free_formula hk hμ hc hη H
  rw [← h2, Reta, ← h3, sum_congr rfl fun j hj => by
    rw [← h4 j (mem_Ico.1 hj).1 (mem_Ico.1 hj).2]]
  ring

/-- **Existence exactly above the threshold.** -/
theorem endemic_exists_iff (hk : 1 ≤ k) (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hc : ∀ j, 1 ≤ j → j ≤ k → 0 < c j) (hηs : 0 ≤ ηs) (hη : ∀ j, 1 ≤ j → j < k → 0 ≤ η j)
    (hσ0 : ∀ j, 1 ≤ j → j < k → 0 ≤ σ j) (hσ1 : ∀ j, 1 ≤ j → j < k → σ j ≤ 1)
    (hσ : ∀ i j, 1 ≤ i → i ≤ j → j < k → σ i ≤ σ j) :
    (∃ s i r, IsEndemic k β γ μ ηs c η σ s i r) ↔ 1 < Reta k β γ μ ηs c η σ := by
  have h := rates hk hμ hc hηs hη hσ0 hσ1 hσ
  have hK : 0 < γ + μ := by linarith
  rw [Reta_eq hk hβ hγ hμ hc hηs hη hσ0 hσ1 hσ]
  set G := F k μ (Cx k c) (ex k ηs η) (wx k σ) (γ + μ) with hG
  have hthr : 1 < β / (γ + μ) * G 0 ↔ (γ + μ) / β < G 0 := by
    rw [div_mul_eq_mul_div, one_lt_div hK, div_lt_iff₀ hβ, mul_comm β]
  rw [hthr]
  constructor
  · rintro ⟨s, i, r, H⟩
    have h1 := ((equilibrium_iff hk _ _ _).1 H.1).1
    have p := mul_pos hβ H.2
    have h2 := (h1.eq_F h hK p.le).1
    have h3 := h1.inf
    rw [h2] at h3
    have h4 := h.F_strictAnti hK le_rfl p
    have h5 : G (β * i) = (γ + μ) / β := by
      rw [eq_div_iff hβ.ne']
      apply mul_left_cancel₀ H.2.ne'
      linarith
    linarith
  · intro h0
    have hb : G (β + 1) ≤ (γ + μ) / β := by
      have h1 := h.F_le (K := γ + μ) (by linarith) (show (0 : ℝ) ≤ β + 1 by linarith)
      have h2 := h.F_pos hK (show (0 : ℝ) ≤ β + 1 by linarith)
      rw [le_div_iff₀ hβ]
      nlinarith
    have hcont : ContinuousOn G (Set.Icc 0 (β + 1)) :=
      (h.F_cont hK).mono fun x hx => hx.1
    obtain ⟨x, ⟨hx0, -⟩, hx⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hb, h0.le⟩
    have hx0' : 0 < x := by
      rcases hx0.lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1] at hx; linarith
    obtain ⟨s, r, H⟩ := exists_of_force (β := β) (i := x / β) hk hγ h hx0 (by positivity)
      (by field_simp) (by rw [← hG, hx]; field_simp)
    exact ⟨s, x / β, r, H, by positivity⟩

/-- **The theorem of the page.** For any number `k ≥ 1` of steps: if `Reta > 1`, there is exactly
one endemic equilibrium; if `Reta ≤ 1`, there is none. -/
theorem endemic_equilibrium (hk : 1 ≤ k) (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ)
    (hc : ∀ j, 1 ≤ j → j ≤ k → 0 < c j) (hηs : 0 ≤ ηs) (hη : ∀ j, 1 ≤ j → j < k → 0 ≤ η j)
    (hσ0 : ∀ j, 1 ≤ j → j < k → 0 ≤ σ j) (hσ1 : ∀ j, 1 ≤ j → j < k → σ j ≤ 1)
    (hσ : ∀ i j, 1 ≤ i → i ≤ j → j < k → σ i ≤ σ j) :
    (1 < Reta k β γ μ ηs c η σ →
      ∃! p : ℝ × ℝ × (ℕ → ℝ), IsEndemic k β γ μ ηs c η σ p.1 p.2.1 p.2.2) ∧
    (Reta k β γ μ ηs c η σ ≤ 1 → ¬ ∃ s i r, IsEndemic k β γ μ ηs c η σ s i r) := by
  have hiff := endemic_exists_iff hk hβ hγ hμ hc hηs hη hσ0 hσ1 hσ
  refine ⟨fun h1 => ?_, fun h1 h2 => absurd (hiff.1 h2) (not_lt.2 h1)⟩
  obtain ⟨s, i, r, H⟩ := hiff.2 h1
  refine ⟨(s, i, r), H, ?_⟩
  rintro ⟨s', i', r'⟩ H'
  obtain ⟨e1, e2, e3⟩ := endemic_unique hk hβ hγ hμ hc hηs hη hσ0 hσ1 hσ H' H
  simp only at e1 e2 e3
  rw [e1, e2, e3]

end model

/-- **Conjecture 4.3** of El Khalifi and Britton: for `k > 2` the model (4.7), with the
susceptibilities `j / k` of the paper, has a unique endemic equilibrium if and only if
`Reta > 1`. -/
theorem conjecture_4_3 (k : ℕ) (hk : 2 < k) (β γ μ ηs : ℝ) (c η : ℕ → ℝ) (hβ : 0 < β)
    (hγ : 0 < γ) (hμ : 0 < μ) (hc : ∀ j, 1 ≤ j → j ≤ k → 0 < c j) (hηs : 0 ≤ ηs)
    (hη : ∀ j, 1 ≤ j → j < k → 0 ≤ η j) :
    (∃! p : ℝ × ℝ × (ℕ → ℝ),
        IsEndemic k β γ μ ηs c η (fun j => (j : ℝ) / k) p.1 p.2.1 p.2.2) ↔
      1 < Reta k β γ μ ηs c η (fun j => (j : ℝ) / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h := endemic_equilibrium (k := k) (σ := fun j => (j : ℝ) / k) (by omega) hβ hγ hμ hc hηs hη
    (fun j _ _ => by positivity)
    (fun j _ hj => by
      have : (j : ℝ) ≤ k := by exact_mod_cast hj.le
      exact (div_le_one hk0).2 this)
    (fun i j _ hij _ => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact div_le_div_of_nonneg_right this hk0.le)
  refine ⟨fun h1 => ?_, h.1⟩
  by_contra hcon
  obtain ⟨p, hp, -⟩ := h1
  exact h.2 (not_lt.1 hcon) ⟨_, _, _, hp⟩

/-- Without vaccination `Reta` is `R0 = β / (γ + μ)`. With `endemic_equilibrium` this gives
Proposition 4.1 of the paper. -/
theorem Reta_no_vaccination (k : ℕ) (β γ μ : ℝ) (c σ : ℕ → ℝ) (hμ : 0 < μ) :
    Reta k β γ μ 0 c (fun _ => 0) σ = β / (γ + μ) := by
  simp [Reta, sHat, rHat, hμ.ne']

end WaningVaccination

#print axioms WaningVaccination.disease_free_unique
#print axioms WaningVaccination.disease_free_formula
#print axioms WaningVaccination.endemic_unique
#print axioms WaningVaccination.endemic_exists_iff
#print axioms WaningVaccination.endemic_equilibrium
#print axioms WaningVaccination.conjecture_4_3
#print axioms WaningVaccination.Reta_no_vaccination
