import Mathlib

/-!
# Boundedness in Lyness' equation with a power

The equation is `xₙ₊₁ = (α + xₙᵏ) / xₙ₋₁ᵏ` with `α > 0`, a real power `k > 0` and positive starting
values. The conjectures are from

E. Camouzis, *Boundedness of solutions of a rational equation with a positive real power*,
Int. J. Difference Equ. 8(2) (2013), 135-178.

There the equation above is "special case 25" (number (5.10) in Section 5) of

  `xₙ₊₁ = (α + β xₙᵏ + γ xₙ₋₁ᵏ) / (A + B xₙᵏ + C xₙ₋₁ᵏ)`                                   (1.1)

**Indices.** The paper starts at `x₋₁, x₀`. Here a sequence is a function `x : ℕ → ℝ`, and
`x 0`, `x 1` are the paper's `x₋₁`, `x₀`. So the paper's `xₙ` is `x (n + 1)`.

**What is proved**, with `c = max (|ln α|, ln (1 + α))` (`cst α` below):

* `abs_log_le_explicit`, `limsup_abs_log_le`: if `0 < k < 1`, every solution satisfies
  `limsup |ln xₙ| ≤ 2 c / (1 - k)²`.
* `bounded_above_and_below`: if `0 < k ≤ 1`, every solution stays between two positive constants.
* `unbounded_of_start`: if `k > 1`, every solution with
  `max (|ln x₀|, |ln x₋₁|) > (k + 1) (k + 2) c / (Θ - 1)`, `Θ = min (k, k / (k - 1))`, is unbounded.
* `conjecture_1_7`, `conjecture_5_5`: Conjectures 1.7 and 5.5 of the paper.
* `conjecture_1_6_case_25`: Conjecture 1.6 for special case 25, which is the case that the paper
  leaves open. `conjecture_1_6_of_other_cases`: Conjecture 1.6, if the other cases are assumed.
  (The paper proves them; those proofs are not formalised here.)
* `tendsto_atTop_of_four_le`, `conjecture_1_3`: Conjecture 1.3 (`k ≥ 4`), for all parameter values.

**The proof.** With `u = ln x` the equation becomes `uₙ₊₁ = k (max (uₙ, 0) - uₙ₋₁) + εₙ`, `|εₙ| ≤ c`.
The function `V (X, Y) = max (-X, 0) + max (-Y, 0) + max (X, Y, 0)` is constant along the
unperturbed recursion with `k = 1`. (It is the piecewise-linear form of Lyness' invariant.)
For `k < 1` two steps multiply `V` at most by `1 - (1 - k)²`, and for `k > 1` three steps multiply
it at least by `Θ`.
-/

open Filter Topology

namespace LynessPowers

/-! ## Definitions used in the statements -/

/-- `x` is a solution of (1.1), `xₙ₊₁ = (α + β xₙᵏ + γ xₙ₋₁ᵏ) / (A + B xₙᵏ + C xₙ₋₁ᵏ)`, with
nonnegative initial values such that the denominator is always positive (the convention of the
paper, p. 136). -/
def IsSolution (k α β γ A B C : ℝ) (x : ℕ → ℝ) : Prop :=
  0 ≤ x 0 ∧ 0 ≤ x 1 ∧ ∀ n, 0 < A + B * x (n + 1) ^ k + C * x n ^ k ∧
    x (n + 2) = (α + β * x (n + 1) ^ k + γ * x n ^ k) / (A + B * x (n + 1) ^ k + C * x n ^ k)

/-- `x` is a positive solution of special case 25, `xₙ₊₁ = (α + xₙᵏ) / xₙ₋₁ᵏ`. -/
def IsLyness (k α : ℝ) (x : ℕ → ℝ) : Prop :=
  0 < x 0 ∧ 0 < x 1 ∧ ∀ n, x (n + 2) = (α + x (n + 1) ^ k) / x n ^ k

/-- The sequence `x` is bounded. -/
def IsBdd (x : ℕ → ℝ) : Prop := ∃ M, ∀ n, |x n| ≤ M

/-- The constant `c = max (|ln α|, ln (1 + α))`. -/
noncomputable def cst (α : ℝ) : ℝ := max |Real.log α| (Real.log (1 + α))

/-- The expansion factor `Θ = min (k, k / (k - 1))`, used for `k > 1`. -/
noncomputable def Theta (k : ℝ) : ℝ := min k (k / (k - 1))

/-! ## The piecewise-linear map -/

/-- The piecewise-linear form of Lyness' invariant. -/
noncomputable def V (X Y : ℝ) : ℝ := max (-X) 0 + max (-Y) 0 + max (max X Y) 0

lemma abs_le_V_left (X Y : ℝ) : |X| ≤ V X Y := by
  unfold V
  rcases abs_cases X with h | h <;> rcases max_cases (-X) 0 with h1 | h1 <;>
    rcases max_cases (-Y) 0 with h2 | h2 <;> rcases max_cases X Y with h3 | h3 <;>
    rcases max_cases (max X Y) 0 with h4 | h4 <;> linarith

lemma abs_le_V_right (X Y : ℝ) : |Y| ≤ V X Y := by
  unfold V
  rcases abs_cases Y with h | h <;> rcases max_cases (-X) 0 with h1 | h1 <;>
    rcases max_cases (-Y) 0 with h2 | h2 <;> rcases max_cases X Y with h3 | h3 <;>
    rcases max_cases (max X Y) 0 with h4 | h4 <;> linarith

lemma V_le (X Y : ℝ) : V X Y ≤ 2 * (|X| + |Y|) := by
  unfold V
  have := neg_abs_le X; have := le_abs_self X; have := neg_abs_le Y; have := le_abs_self Y
  have := abs_nonneg X; have := abs_nonneg Y
  have h1 : max (-X) 0 ≤ |X| := max_le (by linarith) (by linarith)
  have h2 : max (-Y) 0 ≤ |Y| := max_le (by linarith) (by linarith)
  have h3 : max (max X Y) 0 ≤ |X| + |Y| :=
    max_le (max_le (by linarith) (by linarith)) (by linarith)
  linarith

/-- The invariance: `V` is constant along the piecewise-linear Lyness map (`k = 1`). -/
lemma V_invariant (X Y : ℝ) : V (max X 0 - Y) X = V X Y := by
  unfold V
  simp only [max_def]
  split_ifs <;> linarith

lemma max_lip (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := abs_max_sub_max_le_abs a b 0

lemma V_lip (X Y X' Y' : ℝ) : V X' Y' ≤ V X Y + |X' - X| + |Y' - Y| := by
  unfold V
  have a1 := le_abs_self (X' - X); have a2 := neg_abs_le (X' - X)
  have b1 := le_abs_self (Y' - Y); have b2 := neg_abs_le (Y' - Y)
  simp only [max_def]
  split_ifs <;> linarith

/-- Convexity step for `k ≤ 1`. -/
lemma V_step_le {k : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 1) (W X : ℝ) :
    V (k * W) X ≤ (1 - k) * |X| + k * V W X := by
  have h1' : 0 ≤ 1 - k := by linarith
  have e : |X| = max (-X) 0 + max X 0 := by
    rcases abs_cases X with h | h <;> rcases max_cases (-X) 0 with h1 | h1 <;>
      rcases max_cases X 0 with h2 | h2 <;> linarith
  have p1 : max (-(k * W)) 0 = k * max (-W) 0 := by
    rw [mul_max_of_nonneg _ _ h0]; simp
  have p2 : max (max (k * W) X) 0 ≤ (1 - k) * max X 0 + k * max (max W X) 0 := by
    have q1 := mul_nonneg h1' (le_max_right X 0)
    have q2 := mul_nonneg h0 (le_max_right (max W X) 0)
    have q3 := mul_le_mul_of_nonneg_left ((le_max_left W X).trans (le_max_left _ 0)) h0
    have q4 := mul_le_mul_of_nonneg_left ((le_max_right W X).trans (le_max_left _ 0)) h0
    have q5 := mul_le_mul_of_nonneg_left (le_max_left X 0) h1'
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  unfold V
  rw [e, p1]
  linarith

/-- Convexity step for `k ≥ 1`. -/
lemma V_step_ge {k : ℝ} (h1 : 1 ≤ k) (W X : ℝ) :
    k * V W X - (k - 1) * |X| ≤ V (k * W) X := by
  have h0 : 0 ≤ k := by linarith
  have h1' : 0 ≤ k - 1 := by linarith
  have e : |X| = max (-X) 0 + max X 0 := by
    rcases abs_cases X with h | h <;> rcases max_cases (-X) 0 with h1 | h1 <;>
      rcases max_cases X 0 with h2 | h2 <;> linarith
  have p1 : max (-(k * W)) 0 = k * max (-W) 0 := by
    rw [mul_max_of_nonneg _ _ h0]; simp
  have p2 : k * max (max W X) 0 ≤ (k - 1) * max X 0 + max (max (k * W) X) 0 := by
    have q1 := mul_nonneg h1' (le_max_right X 0)
    have q5 := mul_le_mul_of_nonneg_left (le_max_left X 0) h1'
    have q2 := le_max_right (max (k * W) X) 0
    have q3 := (le_max_left (k * W) X).trans (le_max_left _ 0)
    have q4 := (le_max_right (k * W) X).trans (le_max_left _ 0)
    rw [mul_max_of_nonneg _ _ h0, mul_max_of_nonneg _ _ h0]
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  unfold V
  rw [e, p1]
  linarith

/-- The distance from `Y` to the interval `[0, max X 0]`. -/
noncomputable def dst (X Y : ℝ) : ℝ := max (-Y) 0 + max (Y - max X 0) 0

lemma V_eq (X Y : ℝ) : V X Y = |X| + dst X Y := by
  unfold V dst
  rcases abs_cases X with h | h <;> rw [h.1] <;> simp only [max_def] <;>
    split_ifs <;> linarith

lemma dst_nonneg (X Y : ℝ) : 0 ≤ dst X Y :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- For `k ≥ 1`, `V` grows in one step at least by `(k - 1) * dst`. -/
lemma V_grow {k : ℝ} (h1 : 1 ≤ k) (X Y : ℝ) :
    V X Y + (k - 1) * dst X Y ≤ V (k * (max X 0 - Y)) X := by
  have h := V_step_ge h1 (max X 0 - Y) X
  rw [V_invariant] at h
  have e := V_eq X Y
  have : k * V X Y - (k - 1) * |X| = V X Y + (k - 1) * dst X Y := by rw [e]; ring
  linarith

lemma one_lt_Theta {k : ℝ} (hk : 1 < k) : 1 < Theta k := by
  unfold Theta
  refine lt_min hk ?_
  rw [one_lt_div (by linarith)]; linarith

/-- Three steps of the piecewise-linear map multiply `V` at least by `Theta k`. -/
lemma V_three {k : ℝ} (hk : 1 < k) (X Y X1 X2 X3 : ℝ) (e1 : X1 = k * (max X 0 - Y))
    (e2 : X2 = k * (max X1 0 - X)) (e3 : X3 = k * (max X2 0 - X1)) :
    Theta k * V X Y ≤ V X3 X2 := by
  have k1 : 0 < k - 1 := by linarith
  have g0 := V_grow hk.le X Y
  have g1 := V_grow hk.le X1 X
  have g2 := V_grow hk.le X2 X1
  rw [← e1] at g0; rw [← e2] at g1; rw [← e3] at g2
  have n0 := mul_nonneg k1.le (dst_nonneg X Y)
  have n1 := mul_nonneg k1.le (dst_nonneg X1 X)
  have n2 := mul_nonneg k1.le (dst_nonneg X2 X1)
  have Vn : 0 ≤ V X Y := (abs_nonneg _).trans (abs_le_V_left X Y)
  have T1 : Theta k * V X Y ≤ k * V X Y := mul_le_mul_of_nonneg_right (min_le_left _ _) Vn
  -- it is enough to have `V X Y ≤ d0 + d1 + d2`, or `k * V X Y ≤ V X2 X1`
  have key : V X Y ≤ dst X Y + dst X1 X + dst X2 X1 → Theta k * V X Y ≤ V X3 X2 := by
    intro h
    have := mul_le_mul_of_nonneg_left h k1.le
    nlinarith
  have eV := V_eq X Y
  have d0 := dst_nonneg X Y
  have d1 := dst_nonneg X1 X
  have d2 := dst_nonneg X2 X1
  rcases le_or_gt X 0 with hX | hX
  · -- case 1
    apply key
    have : -X ≤ dst X1 X := by
      unfold dst
      have := le_max_left (-X) 0; have := le_max_right (X - max X1 0) 0; linarith
    rw [abs_of_nonpos hX] at eV
    linarith
  rw [max_eq_left hX.le] at e1
  rw [abs_of_pos hX] at eV
  have d1' : X - max X1 0 ≤ dst X1 X := by
    unfold dst
    have := le_max_right (-X) 0; have := le_max_left (X - max X1 0) 0; linarith
  have d2' : X1 - max X2 0 ≤ dst X2 X1 := by
    unfold dst
    have := le_max_right (-X1) 0; have := le_max_left (X1 - max X2 0) 0; linarith
  rcases le_or_gt X1 0 with h1 | h1
  · -- case 2
    apply key
    rw [max_eq_right h1] at d1'
    linarith
  rw [max_eq_left h1.le] at d1' e2
  rcases le_or_gt X1 X with h2 | h2
  · -- case 3
    apply key
    have : X2 ≤ 0 := by rw [e2]; nlinarith
    rw [max_eq_right this] at d2'
    have hY : 0 ≤ Y → V X Y ≤ X := by
      intro hY
      have : Y ≤ X := by
        by_contra h; push Not at h; nlinarith
      unfold V
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left this,
        max_eq_left hX.le]; linarith
    linarith
  have a1 := abs_le_V_right X2 X1
  rw [abs_of_pos h1] at a1
  rcases lt_or_ge Y 0 with hY | hY
  · -- case 4
    have : V X Y = X - Y := by
      unfold V
      rw [max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith : Y ≤ X), max_eq_left hX.le]; ring
    rw [this] at T1 ⊢
    linarith
  · -- case 5
    have hYX : Y ≤ X := by
      by_contra h; push Not at h; nlinarith
    have hV : V X Y = X := by
      unfold V
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left hYX,
        max_eq_left hX.le]; ring
    rw [hV] at T1 ⊢
    have hX2 : 0 < X2 := by rw [e2]; apply mul_pos <;> linarith
    replace d2' : X1 - k * (X1 - X) ≤ dst X2 X1 := by
      rw [max_eq_left hX2.le] at d2'; linarith
    rcases le_or_gt ((k - 1) * (X1 - X)) X with h3 | h3
    · have t := mul_le_mul_of_nonneg_left d2' k1.le
      have main : X1 + (k - 1) * (X1 - k * (X1 - X)) ≤ V X3 X2 := by linarith
      rcases le_or_gt k 2 with k2 | k2
      · have : 0 ≤ (X1 - X) * (k * (2 - k)) := by
          apply mul_nonneg (by linarith); apply mul_nonneg <;> linarith
        nlinarith
      · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hX.le) (le_trans ?_ main)
        rw [div_mul_eq_mul_div, div_le_iff₀ k1]
        have : 0 ≤ (X - (k - 1) * (X1 - X)) * (k * (k - 2)) := by
          apply mul_nonneg (by linarith); apply mul_nonneg <;> linarith
        nlinarith
    · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hX.le) ?_
      have : k / (k - 1) * X ≤ X1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ k1]; nlinarith
      linarith

/-! ## The perturbed recursion, `k < 1` -/

/-- Two steps of the perturbed map contract `V`, up to a constant. -/
lemma V_two_perturbed {k c : ℝ} (h0 : 0 < k) (h1 : k < 1) {u : ℕ → ℝ}
    (hu : ∀ n, |u (n + 2) - k * (max (u (n + 1)) 0 - u n)| ≤ c) (n : ℕ) :
    V (u (n + 3)) (u (n + 2)) ≤ (1 - (1 - k) ^ 2) * V (u (n + 1)) (u n) + 2 * c := by
  have step : ∀ m, V (u (m + 2)) (u (m + 1)) ≤
      (1 - k) * |u (m + 1)| + k * V (u (m + 1)) (u m) + c := by
    intro m
    have a := V_lip (k * (max (u (m + 1)) 0 - u m)) (u (m + 1)) (u (m + 2)) (u (m + 1))
    have b := V_step_le h0.le h1.le (max (u (m + 1)) 0 - u m) (u (m + 1))
    rw [V_invariant] at b
    rw [sub_self, abs_zero] at a
    linarith [hu m]
  have s0 := step n
  have s1 := step (n + 1)
  have z : |u (n + 2)| ≤ k * V (u (n + 1)) (u n) + c := by
    have a := abs_le_V_left (max (u (n + 1)) 0 - u n) (u (n + 1))
    rw [V_invariant] at a
    have b := abs_sub_abs_le_abs_sub (u (n + 2)) (k * (max (u (n + 1)) 0 - u n))
    rw [abs_mul, abs_of_pos h0] at b
    have := mul_le_mul_of_nonneg_left a h0.le
    linarith [hu n]
  have z0 := abs_le_V_left (u (n + 1)) (u n)
  have t1 := mul_le_mul_of_nonneg_left z (by linarith : 0 ≤ 1 - k)
  have t2 := mul_le_mul_of_nonneg_left s0 h0.le
  have t3 := mul_le_mul_of_nonneg_left z0 (mul_nonneg h0.le (by linarith : 0 ≤ 1 - k))
  norm_num [add_assoc] at s1 ⊢
  linarith

/-- For `0 < k < 1`: an explicit bound for every term, which tends to `2 c / (1 - k)²`. -/
lemma contraction {k c : ℝ} (h0 : 0 < k) (h1 : k < 1) {u : ℕ → ℝ}
    (hu : ∀ n, |u (n + 2) - k * (max (u (n + 1)) 0 - u n)| ≤ c) :
    ∃ M, ∀ n, |u n| ≤ 2 * c / (1 - k) ^ 2 + (1 - (1 - k) ^ 2) ^ (n / 2) * M := by
  have hp : 0 < (1 - k) ^ 2 := by have : 0 < 1 - k := by linarith
                                  positivity
  have hq : 0 ≤ 1 - (1 - k) ^ 2 := by nlinarith
  set b := 2 * c / (1 - k) ^ 2 with hb
  have hb' : (1 - k) ^ 2 * b = 2 * c := by
    rw [hb]; exact mul_div_cancel₀ _ hp.ne'
  let v : ℕ → ℝ := fun n => V (u (n + 1)) (u n)
  have main : ∀ n, v n ≤ b + (1 - (1 - k) ^ 2) ^ (n / 2) * (max (v 0 - b) (v 1 - b)) ∧
      v (n + 1) ≤ b + (1 - (1 - k) ^ 2) ^ ((n + 1) / 2) * (max (v 0 - b) (v 1 - b)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · have := le_max_left (v 0 - b) (v 1 - b)
        norm_num; linarith
      · have := le_max_right (v 0 - b) (v 1 - b)
        norm_num; linarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have a : v (n + 2) ≤ _ := V_two_perturbed h0 h1 hu n
      have e : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
      rw [e, pow_succ]
      have := mul_le_mul_of_nonneg_left ih.1 hq
      change v (n + 2) ≤ _
      change v (n + 2) ≤ (1 - (1 - k) ^ 2) * v n + 2 * c at a
      nlinarith
  exact ⟨_, fun n => (abs_le_V_right _ _).trans (main n).1⟩

/-! ## The perturbed recursion, `k > 1` -/

lemma V_three_perturbed {k c : ℝ} (hk : 1 < k) {u : ℕ → ℝ}
    (hu : ∀ n, |u (n + 2) - k * (max (u (n + 1)) 0 - u n)| ≤ c) (n : ℕ) :
    Theta k * V (u (n + 1)) (u n) - (k + 1) * (k + 2) * c ≤ V (u (n + 4)) (u (n + 3)) := by
  have k0 : 0 < k := by linarith
  obtain ⟨X1, e1⟩ : ∃ X1, X1 = k * (max (u (n + 1)) 0 - u n) := ⟨_, rfl⟩
  obtain ⟨X2, e2⟩ : ∃ X2, X2 = k * (max X1 0 - u (n + 1)) := ⟨_, rfl⟩
  obtain ⟨X3, e3⟩ : ∃ X3, X3 = k * (max X2 0 - X1) := ⟨_, rfl⟩
  have h := V_three hk _ _ _ _ _ e1 e2 e3
  have d1 : |u (n + 2) - X1| ≤ c := by rw [e1]; exact hu n
  have d2 : |u (n + 3) - X2| ≤ (k + 1) * c := by
    have a : |u (n + 3) - k * (max (u (n + 2)) 0 - u (n + 1))| ≤ c := hu (n + 1)
    have b := mul_le_mul_of_nonneg_left ((max_lip (u (n + 2)) X1).trans d1) k0.le
    have e : u (n + 3) - X2 = (u (n + 3) - k * (max (u (n + 2)) 0 - u (n + 1))) +
        k * (max (u (n + 2)) 0 - max X1 0) := by rw [e2]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos k0]; linarith
  have d3 : |u (n + 4) - X3| ≤ (k + 1) ^ 2 * c := by
    have a : |u (n + 4) - k * (max (u (n + 3)) 0 - u (n + 2))| ≤ c := hu (n + 2)
    have b := mul_le_mul_of_nonneg_left ((max_lip (u (n + 3)) X2).trans d2) k0.le
    have b' := mul_le_mul_of_nonneg_left d1 k0.le
    have e : u (n + 4) - X3 = (u (n + 4) - k * (max (u (n + 3)) 0 - u (n + 2))) +
        (k * (max (u (n + 3)) 0 - max X2 0) + - (k * (u (n + 2) - X1))) := by rw [e3]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (k * (max (u (n + 3)) 0 - max X2 0)) (- (k * (u (n + 2) - X1)))
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos k0] at this
    linarith
  have l := V_lip (u (n + 4)) (u (n + 3)) X3 X2
  rw [abs_sub_comm X3, abs_sub_comm X2] at l
  linarith

lemma expansion {k c : ℝ} (hk : 1 < k) {u : ℕ → ℝ}
    (hu : ∀ n, |u (n + 2) - k * (max (u (n + 1)) 0 - u n)| ≤ c)
    (h : (k + 1) * (k + 2) * c / (Theta k - 1) < max |u 1| |u 0|) :
    ¬ ∃ M, ∀ n, |u n| ≤ M := by
  rintro ⟨M, hM⟩
  have ht := one_lt_Theta hk
  have ht' : 0 < Theta k - 1 := by linarith
  set b := (k + 1) * (k + 2) * c / (Theta k - 1) with hb
  have hb' : (Theta k - 1) * b = (k + 1) * (k + 2) * c := by rw [hb]; field_simp
  have h0 : 0 < V (u 1) (u 0) - b := by
    have := max_le (abs_le_V_left (u 1) (u 0)) (abs_le_V_right (u 1) (u 0)); linarith
  have main : ∀ j : ℕ, Theta k ^ j * (V (u 1) (u 0) - b) ≤ V (u (3 * j + 1)) (u (3 * j)) - b := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have a := V_three_perturbed hk hu (3 * j)
      have := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ Theta k)
      rw [pow_succ, show 3 * (j + 1) + 1 = 3 * j + 4 by ring, show 3 * (j + 1) = 3 * j + 3 by ring]
      nlinarith
  have lim : Tendsto (fun j : ℕ => Theta k ^ j * (V (u 1) (u 0) - b)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ht).atTop_mul_const h0
  obtain ⟨j, hj⟩ := (lim.eventually_gt_atTop (4 * M - b)).exists
  have := V_le (u (3 * j + 1)) (u (3 * j))
  linarith [main j, hM (3 * j + 1), hM (3 * j)]

/-! ## From the equation to the recursion -/

lemma abs_log_add_exp_sub {α : ℝ} (hα : 0 < α) (s : ℝ) :
    |Real.log (α + Real.exp s) - max s 0| ≤ cst α := by
  have he := Real.exp_pos s
  have hc1 := le_max_left |Real.log α| (Real.log (1 + α))
  have hc2 := le_max_right |Real.log α| (Real.log (1 + α))
  have hc0 := (abs_nonneg _).trans hc1
  have hl := neg_abs_le (Real.log α)
  unfold cst
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs, sub_zero, abs_le]
    have : Real.exp s ≤ 1 := Real.exp_le_one_iff.2 hs
    have a := Real.log_le_log hα (by linarith : α ≤ α + Real.exp s)
    have b := Real.log_le_log (by linarith) (by linarith : α + Real.exp s ≤ 1 + α)
    constructor <;> linarith
  · rw [max_eq_left hs.le, abs_le]
    have h1 : 1 ≤ Real.exp s := Real.one_le_exp hs.le
    have a := Real.log_le_log he (by linarith : Real.exp s ≤ α + Real.exp s)
    have b := Real.log_le_log (by linarith)
      (by nlinarith : α + Real.exp s ≤ (1 + α) * Real.exp s)
    rw [Real.log_mul (by linarith) he.ne'] at b
    rw [Real.log_exp] at a b
    constructor <;> linarith

lemma IsLyness.pos {k α : ℝ} (hα : 0 < α) {x : ℕ → ℝ} (h : IsLyness k α x) (n : ℕ) : 0 < x n := by
  have : 0 < x n ∧ 0 < x (n + 1) := by
    induction n with
    | zero => exact ⟨h.1, h.2.1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have a := Real.rpow_pos_of_pos ih.1 k
      have b := Real.rpow_pos_of_pos ih.2 k
      rw [show n + 1 + 1 = n + 2 by ring, h.2.2 n]
      positivity
  exact this.1

/-- The logarithms satisfy the perturbed piecewise-linear recursion. -/
lemma IsLyness.log_rec {k α : ℝ} (hk : 0 < k) (hα : 0 < α) {x : ℕ → ℝ} (h : IsLyness k α x)
    (n : ℕ) : |Real.log (x (n + 2)) -
      k * (max (Real.log (x (n + 1))) 0 - Real.log (x n))| ≤ cst α := by
  have p0 := h.pos hα n
  have p1 := h.pos hα (n + 1)
  have q0 := Real.rpow_pos_of_pos p0 k
  have q1 := Real.rpow_pos_of_pos p1 k
  have e : x (n + 1) ^ k = Real.exp (k * Real.log (x (n + 1))) := by
    rw [Real.rpow_def_of_pos p1, mul_comm]
  have m : max (k * Real.log (x (n + 1))) 0 = k * max (Real.log (x (n + 1))) 0 := by
    rw [mul_max_of_nonneg _ _ hk.le, mul_zero]
  have := abs_log_add_exp_sub hα (k * Real.log (x (n + 1)))
  rw [m, ← e] at this
  rw [h.2.2 n, Real.log_div (by positivity) q0.ne', Real.log_rpow p0]
  convert this using 2
  ring

/-- A bound for `|ln x|` gives a positive lower and an upper bound for `x`. -/
lemma bounds_of_abs_log {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) {K : ℝ}
    (h : ∀ n, |Real.log (x n)| ≤ K) : ∃ m M, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M := by
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _, fun n => ?_⟩
  have := abs_le.1 (h n)
  exact ⟨(Real.le_log_iff_exp_le (hx n)).1 this.1, (Real.log_le_iff_le_exp (hx n)).1 this.2⟩

/-! ## Theorem 1: `0 < k ≤ 1` -/

/-- **Theorem 1, explicit form.** Let `0 < k < 1`. For every solution there is a constant `M` with
`|ln x n| ≤ 2 c / (1 - k)² + (1 - (1 - k)²) ^ ⌊n / 2⌋ * M` for all `n`. -/
theorem abs_log_le_explicit {k α : ℝ} (h0 : 0 < k) (h1 : k < 1) (hα : 0 < α) {x : ℕ → ℝ}
    (h : IsLyness k α x) :
    ∃ M, ∀ n, |Real.log (x n)| ≤
      2 * cst α / (1 - k) ^ 2 + (1 - (1 - k) ^ 2) ^ (n / 2) * M :=
  contraction h0 h1 (u := fun n => Real.log (x n)) (h.log_rec h0 hα)

/-- Every solution enters each neighbourhood of the explicit interval and stays there. -/
theorem eventually_abs_log_le {k α : ℝ} (h0 : 0 < k) (h1 : k < 1) (hα : 0 < α) {x : ℕ → ℝ}
    (h : IsLyness k α x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, |Real.log (x n)| ≤ 2 * cst α / (1 - k) ^ 2 + ε := by
  obtain ⟨M, hM⟩ := abs_log_le_explicit h0 h1 hα h
  have t0 : Tendsto (fun n : ℕ => (1 - (1 - k) ^ 2) ^ (n / 2) * M) atTop (𝓝 (0 * M)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith) (by nlinarith)).comp
      (Nat.tendsto_div_const_atTop (by norm_num))).mul_const M
  rw [zero_mul] at t0
  filter_upwards [t0.eventually_lt_const hε] with n hn
  linarith [hM n]

/-- **Theorem 1.** Let `0 < k < 1` and `α > 0`. Every solution of `xₙ₊₁ = (α + xₙᵏ) / xₙ₋₁ᵏ`
satisfies `limsup |ln xₙ| ≤ 2 c / (1 - k)²`. -/
theorem limsup_abs_log_le {k α : ℝ} (h0 : 0 < k) (h1 : k < 1) (hα : 0 < α) {x : ℕ → ℝ}
    (h : IsLyness k α x) :
    limsup (fun n => |Real.log (x n)|) atTop ≤ 2 * cst α / (1 - k) ^ 2 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le ?_ (eventually_abs_log_le h0 h1 hα h hε)
  refine IsBoundedUnder.isCoboundedUnder_le ⟨0, ?_⟩
  rw [eventually_map]
  exact Eventually.of_forall fun n => abs_nonneg _

/-- For `k = 1` Lyness' invariant bounds every solution. -/
lemma bounds_of_eq_one {α : ℝ} (hα : 0 < α) {x : ℕ → ℝ} (h : IsLyness 1 α x) :
    ∃ m M, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M := by
  have hp := h.pos hα
  let I : ℕ → ℝ := fun n => (α + x n + x (n + 1)) * (1 + 1 / x n) * (1 + 1 / x (n + 1))
  have hI : ∀ n, I n = I 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      have e := h.2.2 n
      rw [Real.rpow_one, Real.rpow_one] at e
      have p0 := hp n
      have p1 := hp (n + 1)
      change (α + x (n + 1) + x (n + 2)) * (1 + 1 / x (n + 1)) * (1 + 1 / x (n + 2)) =
        (α + x n + x (n + 1)) * (1 + 1 / x n) * (1 + 1 / x (n + 1))
      rw [e]
      have : 0 < α + x (n + 1) := by linarith
      field_simp
      ring
  have key : ∀ n, x n ≤ I 0 ∧ α ≤ I 0 * x n := by
    intro n
    have p0 := hp n
    have p1 := hp (n + 1)
    have q0 : 0 < 1 / x n := by positivity
    have q1 : 0 < 1 / x (n + 1) := by positivity
    have a : (α + x n + x (n + 1)) * (1 + 1 / x n) ≤ I 0 := by
      rw [← hI n]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    have e : (α + x n + x (n + 1)) * (1 + 1 / x n) * x n = (α + x n + x (n + 1)) * (x n + 1) := by
      field_simp
    have b := mul_le_mul_of_nonneg_right a p0.le
    rw [e] at b
    constructor
    · nlinarith [mul_pos (by positivity : 0 < α + x n + x (n + 1)) q0]
    · nlinarith [mul_pos (by positivity : 0 < α + x n + x (n + 1)) p0]
  have I0 : 0 < I 0 := (hp 0).trans_le (key 0).1
  exact ⟨α / I 0, I 0, by positivity, fun n =>
    ⟨by rw [div_le_iff₀ I0]; linarith [(key n).2], (key n).1⟩⟩

/-- **Corollary.** Let `0 < k ≤ 1` and `α > 0`. Every solution of `xₙ₊₁ = (α + xₙᵏ) / xₙ₋₁ᵏ` stays
between two positive constants. -/
theorem bounded_above_and_below {k α : ℝ} (h0 : 0 < k) (h1 : k ≤ 1) (hα : 0 < α) {x : ℕ → ℝ}
    (h : IsLyness k α x) : ∃ m M, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M := by
  rcases h1.lt_or_eq with h1 | rfl
  · obtain ⟨M, hM⟩ := abs_log_le_explicit h0 h1 hα h
    refine bounds_of_abs_log (h.pos hα) (K := 2 * cst α / (1 - k) ^ 2 + |M|) fun n => ?_
    have q0 : 0 ≤ 1 - (1 - k) ^ 2 := by nlinarith
    have q1 : 1 - (1 - k) ^ 2 ≤ 1 := by nlinarith
    have a := mul_le_mul_of_nonneg_left (le_abs_self M) (pow_nonneg q0 (n / 2))
    have b := mul_le_mul_of_nonneg_right (pow_le_one₀ q0 q1 (n := n / 2)) (abs_nonneg M)
    linarith [hM n]
  · exact bounds_of_eq_one hα h

lemma isBdd_of_bounds {x : ℕ → ℝ} (h : ∃ m M, 0 < m ∧ ∀ n, m ≤ x n ∧ x n ≤ M) : IsBdd x := by
  obtain ⟨m, M, hm, h⟩ := h
  exact ⟨M, fun n => by rw [abs_of_pos (hm.trans_le (h n).1)]; exact (h n).2⟩

/-- **Conjecture 1.7** (p. 139): "Assume that k ∈ (0, 1]. Prove that every solution of the special
case 25: xₙ₊₁ = (α + xₙᵏ) / xₙ₋₁ᵏ, n = 0, 1, ..., is bounded." -/
theorem conjecture_1_7 {k α : ℝ} (hk : k ∈ Set.Ioc 0 1) (hα : 0 < α) (x : ℕ → ℝ)
    (h : IsLyness k α x) : IsBdd x :=
  isBdd_of_bounds (bounded_above_and_below hk.1 hk.2 hα h)

/-! ## Theorem 2: `k > 1` -/

/-- **Theorem 2.** Let `k > 1` and `α > 0`. Every solution of `xₙ₊₁ = (α + xₙᵏ) / xₙ₋₁ᵏ` with
`max (|ln x₀|, |ln x₋₁|) > (k + 1) (k + 2) c / (Θ - 1)` is unbounded. -/
theorem unbounded_of_start {k α : ℝ} (hk : 1 < k) (hα : 0 < α) {x : ℕ → ℝ} (h : IsLyness k α x)
    (hs : (k + 1) * (k + 2) * cst α / (Theta k - 1) < max |Real.log (x 1)| |Real.log (x 0)|) :
    ¬ IsBdd x := by
  rintro ⟨M, hM⟩
  have k0 : 0 < k := by linarith
  have hp := h.pos hα
  have hM' : ∀ n, x n ≤ M := fun n => (le_abs_self _).trans (hM n)
  have M0 : 0 < M := (hp 0).trans_le (hM' 0)
  refine expansion hk (u := fun n => Real.log (x n)) (h.log_rec k0 hα) hs
    ⟨max (Real.log M) (-(Real.log (α / M) / k)), fun n => ?_⟩
  have up : Real.log (x n) ≤ Real.log M := Real.log_le_log (hp n) (hM' n)
  have low : Real.log (α / M) / k ≤ Real.log (x n) := by
    have q0 := Real.rpow_pos_of_pos (hp n) k
    have q1 := Real.rpow_pos_of_pos (hp (n + 1)) k
    have a := hM' (n + 2)
    rw [h.2.2 n, div_le_iff₀ q0] at a
    have b : α / M ≤ x n ^ k := by rw [div_le_iff₀ M0]; linarith
    have := Real.log_le_log (by positivity) b
    rw [Real.log_rpow (hp n)] at this
    rw [div_le_iff₀ k0]; linarith
  rw [abs_le]
  constructor
  · linarith [le_max_right (Real.log M) (-(Real.log (α / M) / k))]
  · exact up.trans (le_max_left _ _)

/-- The solution of `xₙ₊₁ = f (xₙ, xₙ₋₁)` with the initial values `a` (`= x₋₁`), `b` (`= x₀`). -/
noncomputable def orbit (f : ℝ → ℝ → ℝ) (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | n + 2 => f (orbit f a b (n + 1)) (orbit f a b n)

/-- **Conjecture 5.5** (p. 166): "Prove that (5.10) possesses unbounded solutions for each
k ∈ (1, ∞)." Here (5.10) is `xₙ₊₁ = (α + xₙᵏ) / xₙ₋₁ᵏ`. The paper does not say for which `α`; the
theorem gives an unbounded solution for every `α > 0`. -/
theorem conjecture_5_5 {k : ℝ} (hk : k ∈ Set.Ioi 1) {α : ℝ} (hα : 0 < α) :
    ∃ x, IsLyness k α x ∧ ¬ IsBdd x := by
  set R := (k + 1) * (k + 2) * cst α / (Theta k - 1) with hR
  have hx : IsLyness k α (orbit (fun x y => (α + x ^ k) / y ^ k) 1 (Real.exp (R + 1))) :=
    ⟨one_pos, Real.exp_pos _, fun n => rfl⟩
  refine ⟨_, hx, unbounded_of_start hk hα hx ?_⟩
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  change _ < |Real.log (Real.exp (R + 1))|
  rw [Real.log_exp]
  linarith [le_abs_self (R + 1)]

/-! ## Conjecture 1.6 -/

/-- Special case 25 of (1.1) with all its parameters, `xₙ₊₁ = (α + β xₙᵏ) / (C xₙ₋₁ᵏ)`: every
solution is bounded if `0 < k ≤ 1`. -/
theorem case_25_bounded {k α β C : ℝ} (hk : k ∈ Set.Ioc 0 1) (hα : 0 < α) (hβ : 0 < β)
    (hC : 0 < C) (x : ℕ → ℝ) (h : IsSolution k α β 0 0 0 C x) : IsBdd x := by
  obtain ⟨s0, s1, h⟩ := h
  have ne : ∀ n, x n ≠ 0 := by
    intro n hn
    have := (h n).1
    rw [hn, Real.zero_rpow hk.1.ne'] at this
    simp at this
  have p0 : 0 < x 0 := lt_of_le_of_ne s0 (ne 0).symm
  have p1 : 0 < x 1 := lt_of_le_of_ne s1 (ne 1).symm
  have hp : ∀ n, 0 < x n ∧ 0 < x (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨p0, p1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have b := Real.rpow_pos_of_pos ih.2 k
      rw [show n + 1 + 1 = n + 2 by ring, (h n).2]
      refine div_pos ?_ (h n).1
      rw [zero_mul, add_zero]; positivity
  -- the change of variables `x = l * y`, `l = β / C`
  obtain ⟨l, hl⟩ : ∃ l, l = β / C := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have lk := Real.rpow_pos_of_pos l0 k
  have hy : IsLyness k (α / (β * l ^ k)) (fun n => x n / l) := by
    refine ⟨div_pos p0 l0, div_pos p1 l0, fun n => ?_⟩
    have a := Real.rpow_pos_of_pos (hp n).1 k
    have b := Real.rpow_pos_of_pos (hp n).2 k
    have e : β = l * C := by rw [hl]; field_simp
    simp only
    rw [(h n).2, Real.div_rpow (hp n).1.le l0.le, Real.div_rpow (hp n).2.le l0.le, e]
    field_simp
    ring
  obtain ⟨M, hM⟩ := conjecture_1_7 hk (by positivity) _ hy
  refine ⟨M * l, fun n => ?_⟩
  have := hM n
  rwa [abs_div, abs_of_pos l0, div_le_iff₀ l0] at this

/-- **Conjecture 1.6 for special case 25** (p. 139): "Assume that k ∈ (0, 1/2]. Show that every
solution of (1.1) is bounded." The paper proves this in all special cases except this one. -/
theorem conjecture_1_6_case_25 {k α β C : ℝ} (hk : k ∈ Set.Ioc 0 (1 / 2)) (hα : 0 < α)
    (hβ : 0 < β) (hC : 0 < C) (x : ℕ → ℝ) (h : IsSolution k α β 0 0 0 C x) : IsBdd x :=
  case_25_bounded ⟨hk.1, hk.2.trans (by norm_num)⟩ hα hβ hC x h

/-- **Conjecture 1.6, conditional form.** The hypothesis `other` says that for this `k` every
solution of (1.1) is bounded in all special cases except 25. (The paper proves it for
`0 < k ≤ 1/2`; it is NOT proved here.) Then every solution of (1.1) is bounded. -/
theorem conjecture_1_6_of_other_cases {k : ℝ} (hk : k ∈ Set.Ioc 0 (1 / 2))
    (other : ∀ α β γ A B C : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ A → 0 ≤ B → 0 ≤ C →
      0 < α + β + γ → 0 < A + B + C →
      ¬ (0 < α ∧ 0 < β ∧ γ = 0 ∧ A = 0 ∧ B = 0 ∧ 0 < C) →
      ∀ x, IsSolution k α β γ A B C x → IsBdd x) :
    ∀ α β γ A B C : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ A → 0 ≤ B → 0 ≤ C →
      0 < α + β + γ → 0 < A + B + C →
      ∀ x, IsSolution k α β γ A B C x → IsBdd x := by
  intro α β γ A B C hα hβ hγ hA hB hC hn hd x h
  by_cases c : 0 < α ∧ 0 < β ∧ γ = 0 ∧ A = 0 ∧ B = 0 ∧ 0 < C
  · obtain ⟨h1, h2, rfl, rfl, rfl, h6⟩ := c
    exact conjecture_1_6_case_25 hk h1 h2 h6 x h
  · exact other α β γ A B C hα hβ hγ hA hB hC hn hd c x h

/-! ## Conjecture 1.3 -/

/-- **Theorem 3.** Let `k ≥ 4`, `B = 0`, `β, C > 0`, `α, γ, A ≥ 0`, and let `m > 1`,
`m ≥ (A + C) / β`. Every solution of (1.1) with `x₋₁ ≥ 1` and `x₀ ≥ m x₋₁²` tends to infinity.
These are the special cases 6, 14, 25, 27, 29, 35, 42, 47, for all values of the parameters. -/
theorem tendsto_atTop_of_four_le {k α β γ A C m : ℝ} (hk : 4 ≤ k) (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (_hC : 0 < C) (hm : 1 < m) (hm' : (A + C) / β ≤ m) {x : ℕ → ℝ}
    (h : IsSolution k α β γ A 0 C x) (h0 : 1 ≤ x 0) (h1 : m * x 0 ^ 2 ≤ x 1) :
    Tendsto x atTop atTop := by
  have inv : ∀ n, 1 ≤ x n ∧ m * x n ^ 2 ≤ x (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      obtain ⟨hy, hz⟩ := ih
      have e := (h.2.2 n).2
      have d := (h.2.2 n).1
      rw [show n + 1 + 1 = n + 2 by ring, e]
      generalize x n = y at *
      generalize x (n + 1) = z at *
      have y0 : 0 < y := by linarith
      have yz : y ≤ z := by nlinarith
      have z0 : 0 < z := by linarith
      refine ⟨by linarith, ?_⟩
      have m0 : 0 < m := by linarith
      have yk := Real.rpow_pos_of_pos y0 k
      have zk := Real.rpow_pos_of_pos z0 k
      have yk1 : 1 ≤ y ^ k := Real.one_le_rpow hy (by linarith)
      -- `(z / y) ^ k ≥ (z / y) ^ 4 ≥ m² z²`
      have r1 : 1 ≤ z / y := by rw [one_le_div y0]; exact yz
      have r2 : (z / y) ^ 4 ≤ (z / y) ^ k := by
        have := Real.rpow_le_rpow_of_exponent_le r1 hk
        rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      have r3 : m ^ 2 * z ^ 2 ≤ (z / y) ^ 4 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have := pow_le_pow_left₀ (by positivity) hz 2
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg z)]
      have r4 : m ^ 2 * z ^ 2 * y ^ k ≤ z ^ k := by
        have := r3.trans r2
        rwa [Real.div_rpow z0.le y0.le, le_div_iff₀ yk] at this
      have r5 : A + C ≤ m * β := by rwa [div_le_iff₀ hβ] at hm'
      rw [le_div_iff₀ d]
      have t1 : A + 0 * z ^ k + C * y ^ k ≤ m * β * y ^ k := by
        nlinarith [mul_le_mul_of_nonneg_right r5 yk.le, mul_le_mul_of_nonneg_left yk1 hA]
      have t2 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ m * z ^ 2)
      have t3 := mul_le_mul_of_nonneg_left r4 hβ.le
      have t4 := mul_nonneg hγ yk.le
      linarith
  have grow : ∀ n : ℕ, m ^ n ≤ x n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have := inv n
      have a : x n ≤ x n ^ 2 := by nlinarith [this.1]
      have b := mul_le_mul_of_nonneg_left (ih.trans a) (by linarith : 0 ≤ m)
      rw [pow_succ]
      linarith [this.2]
  exact tendsto_atTop_mono grow (tendsto_pow_atTop_atTop_of_one_lt hm)

/-- For `k ≥ 4`, `B = 0`, `β, C > 0` and `α, γ, A ≥ 0`, equation (1.1) has a solution that tends to
infinity, so an unbounded one. -/
theorem exists_unbounded_of_four_le {k α β γ A C : ℝ} (hk : 4 ≤ k) (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hC : 0 < C) :
    ∃ x, IsSolution k α β γ A 0 C x ∧ Tendsto x atTop atTop ∧ ¬ IsBdd x := by
  obtain ⟨m, hm, hm'⟩ : ∃ m, 1 < m ∧ (A + C) / β ≤ m :=
    ⟨max 2 ((A + C) / β), lt_max_of_lt_left (by norm_num), le_max_right _ _⟩
  let x := orbit (fun x y => (α + β * x ^ k + γ * y ^ k) / (A + 0 * x ^ k + C * y ^ k)) 1 m
  have hp : ∀ n, 0 < x n ∧ 0 < x (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨one_pos, by change 0 < m; linarith⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have a := Real.rpow_pos_of_pos ih.1 k
      have b := Real.rpow_pos_of_pos ih.2 k
      change 0 < (α + β * x (n + 1) ^ k + γ * x n ^ k) / (A + 0 * x (n + 1) ^ k + C * x n ^ k)
      positivity
  have hx : IsSolution k α β γ A 0 C x := by
    refine ⟨(hp 0).1.le, (hp 0).2.le, fun n => ⟨?_, rfl⟩⟩
    have a := Real.rpow_pos_of_pos (hp n).1 k
    have b := Real.rpow_pos_of_pos (hp n).2 k
    positivity
  have t := tendsto_atTop_of_four_le hk hα hβ hγ hA hC hm hm' hx le_rfl
    (by change m * 1 ^ 2 ≤ m; linarith)
  refine ⟨x, hx, t, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := (t.eventually_gt_atTop M).exists
  linarith [hM n, le_abs_self (x n)]

/-- **Conjecture 1.3** (p. 137): "... prove that when k ∈ [4, ∞), for each one of these five special
cases there exist unbounded solutions in a certain parameter range and for some initial
conditions." The five cases are, in this order,
27: `(β xₙᵏ + γ xₙ₋₁ᵏ) / (C xₙ₋₁ᵏ)`, 29: `(α + β xₙᵏ) / (A + C xₙ₋₁ᵏ)`,
35: `(β xₙᵏ + γ xₙ₋₁ᵏ) / (A + C xₙ₋₁ᵏ)`, 42: `(α + β xₙᵏ + γ xₙ₋₁ᵏ) / (C xₙ₋₁ᵏ)`,
47: `(α + β xₙᵏ + γ xₙ₋₁ᵏ) / (A + C xₙ₋₁ᵏ)`.
The unbounded solutions exist for all positive values of the parameters. -/
theorem conjecture_1_3 {k : ℝ} (hk : k ∈ Set.Ici 4) {α β γ A C : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hA : 0 < A) (hC : 0 < C) :
    (∃ x, IsSolution k 0 β γ 0 0 C x ∧ ¬ IsBdd x) ∧
    (∃ x, IsSolution k α β 0 A 0 C x ∧ ¬ IsBdd x) ∧
    (∃ x, IsSolution k 0 β γ A 0 C x ∧ ¬ IsBdd x) ∧
    (∃ x, IsSolution k α β γ 0 0 C x ∧ ¬ IsBdd x) ∧
    (∃ x, IsSolution k α β γ A 0 C x ∧ ¬ IsBdd x) := by
  have key : ∀ α γ A : ℝ, 0 ≤ α → 0 ≤ γ → 0 ≤ A →
      ∃ x, IsSolution k α β γ A 0 C x ∧ ¬ IsBdd x := by
    intro α γ A h1 h2 h3
    obtain ⟨x, a, -, b⟩ := exists_unbounded_of_four_le hk h1 hβ h2 h3 hC
    exact ⟨x, a, b⟩
  exact ⟨key _ _ _ le_rfl hγ.le le_rfl, key _ _ _ hα.le le_rfl hA.le,
    key _ _ _ le_rfl hγ.le hA.le, key _ _ _ hα.le hγ.le le_rfl, key _ _ _ hα.le hγ.le hA.le⟩

end LynessPowers

#print axioms LynessPowers.abs_log_le_explicit
#print axioms LynessPowers.eventually_abs_log_le
#print axioms LynessPowers.limsup_abs_log_le
#print axioms LynessPowers.bounded_above_and_below
#print axioms LynessPowers.conjecture_1_7
#print axioms LynessPowers.unbounded_of_start
#print axioms LynessPowers.conjecture_5_5
#print axioms LynessPowers.case_25_bounded
#print axioms LynessPowers.conjecture_1_6_case_25
#print axioms LynessPowers.conjecture_1_6_of_other_cases
#print axioms LynessPowers.tendsto_atTop_of_four_le
#print axioms LynessPowers.exists_unbounded_of_four_le
#print axioms LynessPowers.conjecture_1_3
