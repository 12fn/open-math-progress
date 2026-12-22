import Mathlib

/-!
# Best quadratic heat-transport bound in the HK8 convection model, last regime

Source model and optimisation: Olson, Goluskin, Schultz, Doering, Physica D 415 (2020) 132748.
-/

namespace HK8

open Finset

/-- States are ordered `ψ₁₁, ψ₀₁, ψ₁₂, θ₁₁, θ₀₂, θ₁₂, ψ₀₃, θ₀₄`. -/
abbrev State := Fin 8 → ℝ

/-- Linear part of the HK8 vector field. -/
noncomputable def lin (k σ R : ℝ) (x : State) : State :=
  ![-σ * (k ^ 2 + 1) * x 0 + σ * (k / (k ^ 2 + 1)) * x 3,
    -σ * x 1,
    -σ * (k ^ 2 + 4) * x 2 - σ * (k / (k ^ 2 + 4)) * x 5,
    -(k ^ 2 + 1) * x 3 + R * k * x 0,
    -4 * x 4,
    -(k ^ 2 + 4) * x 5 - R * k * x 2,
    -9 * σ * x 6,
    -16 * x 7]

/-- Quadratic part of the HK8 vector field. -/
noncomputable def nonlin (k : ℝ) (x : State) : State :=
  ![k / 2 * ((k ^ 2 + 3) / (k ^ 2 + 1)) * x 1 * x 2
      - 3 * k / 2 * ((k ^ 2 - 5) / (k ^ 2 + 1)) * x 2 * x 6,
    -(3 * k / 4) * x 0 * x 2,
    -(1 / 2) * (k ^ 3 / (k ^ 2 + 4)) * x 0 * x 1
      + 3 * k / 2 * ((k ^ 2 - 8) / (k ^ 2 + 4)) * x 0 * x 6,
    -k * x 0 * x 4 - k / 2 * x 1 * x 5 + 3 * k / 2 * x 5 * x 6,
    k / 2 * x 0 * x 3,
    k / 2 * x 1 * x 3 - 3 * k / 2 * x 6 * x 3 + 2 * k * x 2 * x 7,
    k / 4 * x 0 * x 2,
    -k * x 2 * x 5]

/-- The HK8 vector field, Eq. (10) of the paper. Equation numbers are those of arXiv v2. -/
noncomputable def field (k σ R : ℝ) (x : State) : State := lin k σ R x + nonlin k x

/-- The quantity whose time average is the truncated Nusselt number. -/
noncomputable def Phi (R : ℝ) (x : State) : ℝ := 1 + 1 / R * (2 * x 4 + 4 * x 7)

/-- An arbitrary real polynomial of degree at most two on the state space. -/
noncomputable def quad (c : ℝ) (b : Fin 8 → ℝ) (a : Fin 8 → Fin 8 → ℝ) (x : State) : ℝ :=
  c + ∑ i, b i * x i + ∑ i, ∑ j, a i j * (x i * x j)

/-- Sum of squares of real polynomials. -/
def IsSOS (p : State → ℝ) : Prop :=
  ∃ (n : ℕ) (q : Fin n → MvPolynomial (Fin 8) ℝ), ∀ x, p x = ∑ i, (MvPolynomial.eval x (q i)) ^ 2

/-- `S = U - Φ - f · ∇V`. -/
noncomputable def S (k σ R U : ℝ) (V : State → ℝ) (x : State) : ℝ :=
  U - Phi R x - fderiv ℝ V x (field k σ R x)

/-- All upper bounds certified by a quadratic auxiliary function and a sum-of-squares condition. -/
def sosBounds (k σ R : ℝ) : Set ℝ := {U | ∃ c b a, IsSOS (S k σ R U (quad c b a))}

/-- The same with pointwise nonnegativity in place of sum of squares. -/
def nonnegBounds (k σ R : ℝ) : Set ℝ := {U | ∃ c b a, ∀ x, 0 ≤ S k σ R U (quad c b a) x}

noncomputable def RL1 (k : ℝ) : ℝ := (k ^ 2 + 1) ^ 3 / k ^ 2
noncomputable def RL2 (k : ℝ) : ℝ := (k ^ 2 + 4) ^ 3 / k ^ 2

/-- `R'(k)` in the case `k > k'`, Eq. (39) of the paper. -/
noncomputable def Rprime (k : ℝ) : ℝ :=
  -15 / (2 * (5 * k ^ 2 - 4)) * RL1 k + √((11 + 5 * k ^ 2) / (5 * k ^ 2 - 4) * RL1 k * RL2 k)

/-- `μ`, Eq. (D.7). -/
noncomputable def mu (k : ℝ) : ℝ :=
  (5 * k ^ 2 - 4) * (k ^ 2 + 1) / ((5 * k ^ 2 + 11) * (k ^ 2 + 4))

/-- The reduced objective, Eq. (D.6), solved for `U`. -/
noncomputable def reducedU (k σ R c5 c8 : ℝ) : ℝ :=
  1 + 1 / (16 * c8) *
    ((8 * R * c8 + 1 / R + 8 * σ * mu k / (k ^ 2 + 1) * c5
        - 16 * ((k ^ 2 + 1) / k) * √(σ * mu k * c5 * c8)) ^ 2
      + (8 * R * c8 + 1 / R + 8 * σ / (k ^ 2 + 4) * c5
        - 16 * ((k ^ 2 + 4) / k) * √(σ * c5 * c8)) ^ 2)

noncomputable def rr (k : ℝ) : ℝ := √((5 * k ^ 2 - 4) / (5 * k ^ 2 + 11))
noncomputable def rho (k : ℝ) : ℝ := √(RL2 k / RL1 k)

/-- The quartic, with `ℓ = R_{L₁}/R`. -/
def quartic (l r ρ m : ℝ) : ℝ :=
  (l * ρ * (ρ + 2 * r - r ^ 2 * ρ) - 2) * m ^ 4
    + 2 * (l * (r ^ 2 + 2 * r * ρ - ρ ^ 2) - 2 * r ^ 2) * m ^ 3
    + (2 * (1 - r ^ 4) - l * (ρ - r) * (r ^ 3 + 3 * r ^ 2 * ρ + 3 * r + ρ)) * m ^ 2
    + 2 * r ^ 2 * (2 - l * (ρ ^ 2 + 2 * r * ρ - r ^ 2)) * m
    + r ^ 2 * (2 * r ^ 2 - l * (r ^ 2 + 2 * r * ρ - 1))

/-- The optimal value as a function of the root. -/
noncomputable def value (l r ρ m : ℝ) : ℝ :=
  1 + 2 * (1 + m) / (1 + m ^ 2) * (1 + m - l * (r + m * ρ) ^ 2 / (r ^ 2 + m))

/-! ## The derivative of a quadratic, and the cubic part of `S` -/

noncomputable def bil (a : Fin 8 → Fin 8 → ℝ) (x y : State) : ℝ :=
  ∑ i, ∑ j, a i j * (x i * y j + y i * x j)

noncomputable def lf (b : Fin 8 → ℝ) (y : State) : ℝ := ∑ i, b i * y i

lemma fderiv_quad (c : ℝ) (b : Fin 8 → ℝ) (a : Fin 8 → Fin 8 → ℝ) (x y : State) :
    fderiv ℝ (quad c b a) x y = lf b y + bil a x y := by
  have hp : ∀ i : Fin 8, HasFDerivAt (fun z : State => z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) i) x := fun i =>
    hasFDerivAt_apply i x
  have h1 : HasFDerivAt (fun z : State => ∑ i, b i * z i)
      (∑ i, b i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ => (hp i).const_mul (b i)
  have h2 : HasFDerivAt (fun z : State => ∑ i, ∑ j, a i j * (z i * z j))
      (∑ i, ∑ j, a i j • (x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) j
        + x j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) i)) x :=
    HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      ((hp i).mul (hp j)).const_mul (a i j)
  have h : HasFDerivAt (quad c b a) _ x := (h1.const_add c).add h2
  rw [h.fderiv]
  simp only [_root_.add_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, lf, bil]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma lin_smul (k σ R t : ℝ) (x : State) : lin k σ R (t • x) = t • lin k σ R x := by
  funext i; fin_cases i <;> simp [lin] <;> ring

lemma nonlin_smul (k t : ℝ) (x : State) : nonlin k (t • x) = t ^ 2 • nonlin k x := by
  funext i; fin_cases i <;> simp [nonlin] <;> ring

lemma lf_add (b) (x y : State) : lf b (x + y) = lf b x + lf b y := by
  simp [lf, mul_add, Finset.sum_add_distrib]

lemma lf_smul (b) (t : ℝ) (x : State) : lf b (t • x) = t * lf b x := by
  simp only [lf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma bil_add (a) (x y z : State) : bil a x (y + z) = bil a x y + bil a x z := by
  simp only [bil, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bil_smul (a) (s t : ℝ) (x y : State) : bil a (s • x) (t • y) = s * t * bil a x y := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A real cubic that is nonnegative everywhere has zero leading coefficient. -/
lemma cubic_lead {p q r s : ℝ} (h : ∀ t : ℝ, 0 ≤ p + q * t + r * t ^ 2 + s * t ^ 3) : s = 0 := by
  by_contra hs
  set M := (|p| + |q| + |r| + 1) / |s| + 1 with hM
  have hs' : 0 < |s| := abs_pos.mpr hs
  have hM1 : 1 ≤ M := by
    have : 0 ≤ (|p| + |q| + |r| + 1) / |s| := by positivity
    linarith
  have hsM : |p| + |q| + |r| + 1 ≤ |s| * M := by
    have : |s| * M = |p| + |q| + |r| + 1 + |s| := by rw [hM]; field_simp
    linarith
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have hMM : M ≤ M ^ 2 := by nlinarith
  have key : |p| + |q| * M + |r| * M ^ 2 < |s| * M ^ 3 := by
    have h1 : (|p| + |q| + |r| + 1) * M ^ 2 ≤ |s| * M * M ^ 2 :=
      mul_le_mul_of_nonneg_right hsM (by positivity)
    nlinarith [abs_nonneg p, abs_nonneg q, abs_nonneg r,
      mul_le_mul_of_nonneg_left hM2 (abs_nonneg p), mul_le_mul_of_nonneg_left hMM (abs_nonneg q)]
  rcases lt_or_gt_of_ne hs with hn | hp
  · have h1 := h M
    rw [abs_of_neg hn] at key
    have := le_abs_self p
    have := mul_le_mul_of_nonneg_right (le_abs_self q) (by linarith : (0:ℝ) ≤ M)
    have := mul_le_mul_of_nonneg_right (le_abs_self r) (by positivity : (0:ℝ) ≤ M ^ 2)
    nlinarith
  · have h1 := h (-M)
    rw [abs_of_pos hp] at key
    have := le_abs_self p
    have := mul_le_mul_of_nonneg_right (neg_abs_le q) (by linarith : (0:ℝ) ≤ M)
    have := mul_le_mul_of_nonneg_right (le_abs_self r) (by positivity : (0:ℝ) ≤ M ^ 2)
    nlinarith

section Lower

variable {k σ R U c : ℝ} {b : Fin 8 → ℝ} {a : Fin 8 → Fin 8 → ℝ}

lemma cubic_zero (h : ∀ x, 0 ≤ S k σ R U (quad c b a) x) (x : State) :
    bil a x (nonlin k x) = 0 := by
  have := cubic_lead (p := U - 1) (q := -(1 / R * (2 * x 4 + 4 * x 7)) - lf b (lin k σ R x))
    (r := -lf b (nonlin k x) - bil a x (lin k σ R x)) (s := -bil a x (nonlin k x)) fun t => by
      have := h (t • x)
      rw [S, fderiv_quad, field, lin_smul, nonlin_smul, lf_add, lf_smul, lf_smul, bil_add,
        bil_smul, bil_smul] at this
      simp only [Phi, Pi.smul_apply, smul_eq_mul] at this
      linarith
  linarith

lemma quad_part (h : ∀ x, 0 ≤ S k σ R U (quad c b a) x) (x : State) :
    0 ≤ U - Phi R x - lf b (lin k σ R x) - lf b (nonlin k x) - bil a x (lin k σ R x) := by
  have h1 := h x
  rw [S, fderiv_quad, field, lf_add, bil_add, cubic_zero h x] at h1
  linarith

/-! ### Linear relations forced by the vanishing cubic part, Eq. (41) -/

lemma relations (hk : 0 < k) (h : ∀ x, 0 ≤ S k σ R U (quad c b a) x) :
    a 0 3 + a 3 0 = 0 ∧ a 2 5 + a 5 2 = 0 ∧ a 4 7 + a 7 4 = 0 ∧
    a 4 4 = 2 * a 3 3 ∧ a 7 7 = 2 * a 5 5 ∧ a 5 5 = a 3 3 ∧
    6 * a 1 1 - (a 1 6 + a 6 1) - 4 * ((k ^ 2 + 3) / (k ^ 2 + 1)) * a 0 0
      + 4 * k ^ 2 / (k ^ 2 + 4) * a 2 2 = 0 ∧
    2 / 3 * a 6 6 - (a 1 6 + a 6 1) - 4 * ((k ^ 2 - 5) / (k ^ 2 + 1)) * a 0 0
      + 4 * ((k ^ 2 - 8) / (k ^ 2 + 4)) * a 2 2 = 0 := by
  have hk0 : k ≠ 0 := hk.ne'
  have C := cubic_zero h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 := C ![1, 0, 0, 0, 1, 0, 0, 0]
    have e2 := C ![-1, 0, 0, 0, 1, 0, 0, 0]
    simp [bil, nonlin, Fin.sum_univ_eight] at e1 e2
    apply mul_left_cancel₀ hk0
    linear_combination -(e1 + e2) / 2
  · have e1 := C ![0, 0, 1, 0, 0, 0, 0, 1]
    have e2 := C ![0, 0, -1, 0, 0, 0, 0, 1]
    simp [bil, nonlin, Fin.sum_univ_eight] at e1 e2
    apply mul_left_cancel₀ hk0
    linear_combination (e1 + e2) / 4
  · have e1 := C ![1, 0, 0, 1, 0, 0, 0, 1]
    have e2 := C ![1, 0, 0, -1, 0, 0, 0, 1]
    have e3 := C ![-1, 0, 0, 1, 0, 0, 0, 1]
    have e4 := C ![-1, 0, 0, -1, 0, 0, 0, 1]
    simp [bil, nonlin, Fin.sum_univ_eight] at e1 e2 e3 e4
    apply mul_left_cancel₀ hk0
    linear_combination (e1 - e2 - e3 + e4) / 2
  · have e1 := C ![1, 0, 0, 1, 1, 0, 0, 0]
    have e2 := C ![1, 0, 0, -1, 1, 0, 0, 0]
    have e3 := C ![-1, 0, 0, 1, 1, 0, 0, 0]
    have e4 := C ![-1, 0, 0, -1, 1, 0, 0, 0]
    simp [bil, nonlin, Fin.sum_univ_eight] at e1 e2 e3 e4
    apply mul_left_cancel₀ hk0
    linear_combination (e1 - e2 - e3 + e4) / 4
  · have e1 := C ![0, 0, 1, 0, 0, 1, 0, 1]
    have e2 := C ![0, 0, 1, 0, 0, -1, 0, 1]
    have e3 := C ![0, 0, -1, 0, 0, 1, 0, 1]
    have e4 := C ![0, 0, -1, 0, 0, -1, 0, 1]
    simp [bil, nonlin, Fin.sum_univ_eight] at e1 e2 e3 e4
    apply mul_left_cancel₀ hk0
    linear_combination -(e1 - e2 - e3 + e4) / 8
  · have e1 := C ![0, 1, 0, 1, 0, 1, 0, 0]
    have e2 := C ![0, 1, 0, 1, 0, -1, 0, 0]
    have e3 := C ![0, 1, 0, -1, 0, 1, 0, 0]
    have e4 := C ![0, 1, 0, -1, 0, -1, 0, 0]
    simp [bil, nonlin, Fin.sum_univ_eight] at e1 e2 e3 e4
    apply mul_left_cancel₀ hk0
    linear_combination (e1 - e2 - e3 + e4) / 4
  · have e1 := C ![1, 1, 1, 0, 0, 0, 0, 0]
    have e2 := C ![1, 1, -1, 0, 0, 0, 0, 0]
    have e3 := C ![-1, 1, 1, 0, 0, 0, 0, 0]
    have e4 := C ![-1, 1, -1, 0, 0, 0, 0, 0]
    simp [bil, nonlin, Fin.sum_univ_eight] at e1 e2 e3 e4
    apply mul_left_cancel₀ hk0
    linear_combination -(e1 - e2 - e3 + e4)
  · have e1 := C ![1, 0, 1, 0, 0, 0, 1, 0]
    have e2 := C ![1, 0, -1, 0, 0, 0, 1, 0]
    have e3 := C ![-1, 0, 1, 0, 0, 0, 1, 0]
    have e4 := C ![-1, 0, -1, 0, 0, 0, 1, 0]
    simp [bil, nonlin, Fin.sum_univ_eight] at e1 e2 e3 e4
    apply mul_left_cancel₀ hk0
    linear_combination (e1 - e2 - e3 + e4) / 3

/-- The quadratic part of `S`, averaged over the four sign symmetries. -/
lemma averaged (hk : 0 < k) (h : ∀ x, 0 ≤ S k σ R U (quad c b a) x) (X P Y T Z W Q O : ℝ) :
    0 ≤ U - 1 - 1 / R * (2 * Z + 4 * O) - b 4 * (-4 * Z + k / 2 * X * T)
      - b 7 * (-16 * O - k * Y * W)
      - 2 * a 0 0 * X * (-σ * (k ^ 2 + 1) * X + σ * (k / (k ^ 2 + 1)) * T)
      + 2 * a 1 1 * σ * P ^ 2
      - 2 * a 2 2 * Y * (-σ * (k ^ 2 + 4) * Y - σ * (k / (k ^ 2 + 4)) * W)
      - 2 * a 3 3 * T * (-(k ^ 2 + 1) * T + R * k * X)
      + 8 * a 4 4 * Z ^ 2
      - 2 * a 5 5 * W * (-(k ^ 2 + 4) * W - R * k * Y)
      + 18 * a 6 6 * σ * Q ^ 2 + 32 * a 7 7 * O ^ 2
      + 10 * σ * (a 1 6 + a 6 1) * P * Q := by
  obtain ⟨r1, r2, r3, -⟩ := relations hk h
  have e1 := quad_part h ![X, P, Y, T, Z, W, Q, O]
  have e2 := quad_part h ![X, -P, -Y, T, Z, -W, -Q, O]
  have e3 := quad_part h ![-X, P, -Y, -T, Z, -W, Q, O]
  have e4 := quad_part h ![-X, -P, Y, -T, Z, W, -Q, O]
  simp [bil, lf, Phi, lin, nonlin, Fin.sum_univ_eight] at e1 e2 e3 e4
  linear_combination (e1 + e2 + e3 + e4) / 4
    - (X * (-(k ^ 2 + 1) * T + R * k * X)
        + T * (-σ * (k ^ 2 + 1) * X + σ * (k / (k ^ 2 + 1)) * T)) * r1
    - (Y * (-(k ^ 2 + 4) * W - R * k * Y)
        + W * (-σ * (k ^ 2 + 4) * Y - σ * (k / (k ^ 2 + 4)) * W)) * r2
    + 20 * Z * O * r3

/-- Weak duality: every admissible `U` is at least the dual value at every `m > 0`. -/
lemma lower_bound {r ρ m : ℝ} (hk : 0 < k) (hR : 0 < R) (hr : 0 < r) (hρ : 0 < ρ)
    (hr2 : r ^ 2 * (5 * k ^ 2 + 11) = 5 * k ^ 2 - 4)
    (hρ2 : ρ ^ 2 * (k ^ 2 + 1) ^ 3 = (k ^ 2 + 4) ^ 3) (hκ : 1 < r * ρ) (hm : 0 < m)
    (h : ∀ x, 0 ≤ S k σ R U (quad c b a) x) :
    value (RL1 k / R) r ρ m ≤ U := by
  have hD : 0 < r ^ 2 + m := by positivity
  have hE : 0 < r + m * ρ := by positivity
  have hM : 0 < 1 + m ^ 2 := by positivity
  set φ := 1 + m - RL1 k / R * (r + m * ρ) ^ 2 / (r ^ 2 + m) with hφ
  have hval : value (RL1 k / R) r ρ m = 1 + 2 * (1 + m) / (1 + m ^ 2) * φ := rfl
  rcases le_or_gt φ 0 with h0 | h0
  · have hU := quad_part h 0
    simp [bil, lf, Phi, lin, nonlin, Fin.sum_univ_eight] at hU
    have : 2 * (1 + m) / (1 + m ^ 2) * φ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
    rw [hval]; linarith
  set A := k ^ 2 + 1 with hA
  set B := k ^ 2 + 4 with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  set u := r * (r + m * ρ) / (r ^ 2 + m) with hu
  set v := (r + m * ρ) / (ρ * (r ^ 2 + m)) with hv
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have hu1 : 1 ≤ u := by
    rw [hu, le_div_iff₀ hD]; nlinarith [mul_lt_mul_of_pos_left hκ hm]
  set τ := R * φ / (1 + m ^ 2) with hτ
  have hτ0 : 0 < τ := by positivity
  set s := A ^ 2 / k * u with hs
  set t := B ^ 2 / k * v with ht
  have hs0 : 0 < s := by positivity
  have ht0 : 0 < t := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X ^ 2 = 8 * τ / (k * s) := ⟨√(8 * τ / (k * s)), Real.sq_sqrt (by positivity)⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y ^ 2 = 8 * τ * m / (k * t) :=
    ⟨√(8 * τ * m / (k * t)), Real.sq_sqrt (by positivity)⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q ^ 2 = 2 * τ * (u - 1) / (27 * u * (5 * k ^ 2 + 11)) :=
    ⟨√(2 * τ * (u - 1) / (27 * u * (5 * k ^ 2 + 11))), Real.sq_sqrt (by
      have : 0 ≤ u - 1 := by linarith
      positivity)⟩
  have hav := averaged hk h X (-27 * q) Y (s * X) τ (-(t * Y)) q (τ * m / 2)
  obtain ⟨-, -, -, r4, r5, r6, r7, r8⟩ := relations hk h
  have hX' : k * s * X ^ 2 = 8 * τ := by rw [hX]; field_simp
  have hY' : k * t * Y ^ 2 = 8 * τ * m := by rw [hY]; field_simp
  have hks : k * s = A ^ 2 * u := by rw [hs]; field_simp
  have hkt : k * t = B ^ 2 * v := by rw [ht]; field_simp
  -- the balance `m (1/v - 1) = r² (1 - 1/u)`
  have hbal : m * (1 / v - 1) = r ^ 2 * (1 - 1 / u) := by
    rw [hu, hv]; field_simp; ring
  have K3 : 2 * σ * A * X ^ 2 - 2 * σ * (k / A) * s * X ^ 2
      + 216 * σ * ((5 * k ^ 2 + 11) / A) * q ^ 2 = 0 := by
    rw [hq, hX, hks]
    have : k / A * s = A * u := by
      rw [div_mul_eq_mul_div, hks]; field_simp
    rw [show 2 * σ * (k / A) * s = 2 * σ * (k / A * s) by ring, this]
    field_simp; ring
  have K5 : 2 * σ * B * Y ^ 2 - 2 * σ * (k / B) * t * Y ^ 2
      - 216 * σ * ((5 * k ^ 2 - 4) / B) * q ^ 2 = 0 := by
    have h1 : k / B * t = B * v := by
      rw [div_mul_eq_mul_div, hkt]; field_simp
    have h2 : Y ^ 2 = 8 * τ / B ^ 2 * (m * (1 / v - 1) + m) := by
      rw [hY, hkt]; field_simp; ring
    have h3 : (1 - v) * (m * (1 / v - 1) + m) = m * (1 / v - 1) := by field_simp; ring
    have h4 : (5 * k ^ 2 - 4) * q ^ 2 = 2 * τ / 27 * (r ^ 2 * (1 - 1 / u)) := by
      rw [hq, ← hr2]; field_simp
    rw [show 2 * σ * (k / B) * t = 2 * σ * (k / B * t) by ring, h1,
      show 216 * σ * ((5 * k ^ 2 - 4) / B) * q ^ 2
        = 216 * σ / B * ((5 * k ^ 2 - 4) * q ^ 2) by ring, h4, ← hbal, ← h3, h2]
    field_simp; ring
  have hsum : A * s + m * (B * t) = k * (R * (1 + m) - (1 + m ^ 2) * τ) := by
    have h1 : (1 + m ^ 2) * τ = R * φ := by rw [hτ]; field_simp
    have h2 : A * s = A ^ 3 / k * u := by rw [hs]; field_simp
    have h3 : B * t = A ^ 3 / k * (ρ ^ 2 * v) := by
      rw [ht, show A ^ 3 / k * (ρ ^ 2 * v) = (ρ ^ 2 * A ^ 3) / k * v by ring, hρ2]; field_simp
    have h4 : u + m * (ρ ^ 2 * v) = (r + m * ρ) ^ 2 / (r ^ 2 + m) := by
      rw [hu, hv]; field_simp
    have h5 : R * φ = R * (1 + m) - A ^ 3 / k ^ 2 * ((r + m * ρ) ^ 2 / (r ^ 2 + m)) := by
      rw [hφ, RL1, ← hA]; field_simp
    rw [h1, h2, h3, h5, ← h4]; field_simp; ring
  have K8 : 2 * A * s ^ 2 * X ^ 2 + 2 * B * t ^ 2 * Y ^ 2 - 2 * R * k * (s * X ^ 2 + t * Y ^ 2)
      + 16 * τ ^ 2 + 16 * τ ^ 2 * m ^ 2 = 0 := by
    apply mul_left_cancel₀ hk.ne'
    linear_combination (2 * A * s - 2 * R * k) * hX' + (2 * B * t - 2 * R * k) * hY'
      + 16 * τ * hsum
  have hfin : 0 ≤ U - 1 - 1 / R * (2 * τ + 2 * τ * m) := by
    linear_combination hav - b 4 / 2 * hX' - b 7 * hY' + a 0 0 * K3 + a 2 2 * K5 + a 3 3 * K8
      + σ * q ^ 2 * (243 * r7 + 27 * r8) + 8 * τ ^ 2 * r4 + 8 * τ ^ 2 * m ^ 2 * r5
      + (2 * B * t ^ 2 * Y ^ 2 - 2 * R * k * t * Y ^ 2 + 16 * τ ^ 2 * m ^ 2) * r6
  have : 1 / R * (2 * τ + 2 * τ * m) = 2 * (1 + m) / (1 + m ^ 2) * φ := by
    rw [hτ]; field_simp
  rw [hval]; linarith

end Lower

/-! ## The reduced family is feasible, by an explicit sum of five squares -/

lemma isSOS_of_five {f : State → ℝ} (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (q : Fin 5 → MvPolynomial (Fin 8) ℝ)
    (h : ∀ x, f x = ∑ i, w i * (MvPolynomial.eval x (q i)) ^ 2) : IsSOS f := by
  refine ⟨5, fun i => MvPolynomial.C √(w i) * q i, fun x => ?_⟩
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.eval_C, mul_pow, Real.sq_sqrt (hw i)]

lemma reduced_feasible {k σ R c5 c8 : ℝ} (hk : 0 < k) (hσ : 0 < σ) (hR : 0 < R)
    (h5k : 0 < 5 * k ^ 2 - 4) (h5 : 0 ≤ c5) (h8 : 0 < c8) :
    reducedU k σ R c5 c8 ∈ sosBounds k σ R := by
  have hμ : 0 < mu k := by unfold mu; positivity
  set c3 := mu k * c5 with hc3
  obtain ⟨p, hp0, hp⟩ : ∃ p, p = √(σ * mu k * c5 * c8) ∧ p ^ 2 = σ * mu k * c5 * c8 :=
    ⟨_, rfl, Real.sq_sqrt (by positivity)⟩
  obtain ⟨q, hq0, hq⟩ : ∃ q, q = √(σ * c5 * c8) ∧ q ^ 2 = σ * c5 * c8 :=
    ⟨_, rfl, Real.sq_sqrt (by positivity)⟩
  set c1 := 8 * (k ^ 2 + 1) * p / k - 4 * R * c8 - 4 * σ * c3 / (k ^ 2 + 1) with hc1
  set c2 := 4 * (k ^ 2 + 4) * q / k - 2 * R * c8 - 2 * σ * c5 / (k ^ 2 + 4) with hc2
  set c9 := 108 * c5 / ((k ^ 2 + 4) * (5 * k ^ 2 + 11)) with hc9
  set c4 := (c9 + 4 * ((k ^ 2 + 3) / (k ^ 2 + 1)) * c3 - 4 * (k ^ 2 / (k ^ 2 + 4)) * c5) / 6 with hc4
  set c10 := 3 / 2 * (c9 + 4 * ((k ^ 2 - 5) / (k ^ 2 + 1)) * c3
    - 4 * ((k ^ 2 - 8) / (k ^ 2 + 4)) * c5) with hc10
  refine ⟨0, ![0, 0, 0, 0, c1, 0, 0, c2],
    ![![c3, 0, 0, 0, 0, 0, 0, 0], ![0, c4, 0, 0, 0, 0, c9, 0], ![0, 0, c5, 0, 0, 0, 0, 0],
      ![0, 0, 0, c8, 0, 0, 0, 0], ![0, 0, 0, 0, 2 * c8, 0, 0, 0], ![0, 0, 0, 0, 0, c8, 0, 0],
      ![0, 0, 0, 0, 0, 0, c10, 0], ![0, 0, 0, 0, 0, 0, 0, 2 * c8]],
    isSOS_of_five
      ![2 * (k ^ 2 + 1) / c8, 2 * (k ^ 2 + 4) / c8,
        20 * σ * c5 / ((k ^ 2 + 4) * (5 * k ^ 2 + 11)), 1 / (16 * c8), 1 / (16 * c8)]
      (by intro i; fin_cases i <;> simp <;> positivity)
      ![MvPolynomial.C p * MvPolynomial.X 0 - MvPolynomial.C c8 * MvPolynomial.X 3,
        MvPolynomial.C q * MvPolynomial.X 2 + MvPolynomial.C c8 * MvPolynomial.X 5,
        MvPolynomial.X 1 + MvPolynomial.C 27 * MvPolynomial.X 6,
        MvPolynomial.C (16 * c8) * MvPolynomial.X 4 + MvPolynomial.C (2 * c1 - 1 / R),
        MvPolynomial.C (32 * c8) * MvPolynomial.X 7 + MvPolynomial.C (4 * c2 - 1 / R)] ?_⟩
  intro x
  have hU : reducedU k σ R c5 c8
      = 1 + 1 / (16 * c8) * ((2 * c1 - 1 / R) ^ 2 + (4 * c2 - 1 / R) ^ 2) := by
    rw [reducedU, ← hp0, ← hq0, hc1, hc2, hc3]; ring
  rw [S, fderiv_quad, hU]
  simp [bil, lf, Phi, field, lin, nonlin, Fin.sum_univ_eight, Fin.sum_univ_five]
  have e1 : 2 * (k ^ 2 + 1) / c8 * p ^ 2 = 2 * (k ^ 2 + 1) * σ * c3 := by
    rw [hp, hc3]; field_simp
  have e2 : 2 * (k ^ 2 + 4) / c8 * q ^ 2 = 2 * (k ^ 2 + 4) * σ * c5 := by
    rw [hq]; field_simp
  have e3 : c3 = (5 * k ^ 2 - 4) * (k ^ 2 + 1) / ((5 * k ^ 2 + 11) * (k ^ 2 + 4)) * c5 := by
    rw [hc3, mu]
  clear_value c3
  linear_combination (norm := skip) (-(x 0 ^ 2)) * e1 - (x 2 ^ 2) * e2
  clear e1 e2 hp hq hp0 hq0 hU
  rw [hc4, hc10, hc9, hc1, hc2]
  clear_value c1 c2 c4 c9 c10
  rw [e3]
  clear e3 hc3
  field_simp
  ring

/-! ## The value at a root of the quartic -/

lemma quartic_root {l r ρ m u v P Q : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hm : 0 < m)
    (hu : u = r * (r + m * ρ) / (r ^ 2 + m)) (hv : v = (r + m * ρ) / (ρ * (r ^ 2 + m)))
    (hP : P = 1 - l * (2 * u - u ^ 2)) (hQ : Q = 1 - l * ρ ^ 2 * (2 * v - v ^ 2))
    (h : quartic l r ρ m = 0) :
    (1 + 2 * m - m ^ 2) * Q = (m ^ 2 + 2 * m - 1) * P := by
  have hD : 0 < r ^ 2 + m := by positivity
  have : (1 + 2 * m - m ^ 2) * Q - (m ^ 2 + 2 * m - 1) * P
      = quartic l r ρ m / (r ^ 2 + m) ^ 2 := by
    rw [hP, hQ, hu, hv, quartic]; field_simp; ring
  rw [h, zero_div] at this
  linarith

lemma value_root {l r ρ m u P : ℝ} (hm : 0 < m) (hm1 : m < 1) (hr : 0 < r)
    (hu : u = r * (r + m * ρ) / (r ^ 2 + m)) (hP : P = 1 - l * (2 * u - u ^ 2))
    (h : quartic l r ρ m = 0) :
    1 + 2 * (1 + m) ^ 2 * P / (1 + 2 * m - m ^ 2) = value l r ρ m := by
  have hD : 0 < r ^ 2 + m := by positivity
  have hE : 0 < 1 + 2 * m - m ^ 2 := by nlinarith
  have hM : 0 < 1 + m ^ 2 := by positivity
  have : 1 + 2 * (1 + m) ^ 2 * P / (1 + 2 * m - m ^ 2) - value l r ρ m
      = -(2 * m * (1 + m)) / ((1 + 2 * m - m ^ 2) * (1 + m ^ 2)) * quartic l r ρ m
        / (r ^ 2 + m) ^ 2 := by
    rw [hP, hu, quartic, value]; field_simp; ring
  rw [h] at this
  simp at this
  linarith

/-- At a root of the quartic an explicit point of the reduced problem attains `value`. -/
lemma attained {k σ R r ρ m : ℝ} (hk : 0 < k) (hσ : 0 < σ) (hR : 0 < R) (hr : 0 < r) (hρ : 0 < ρ)
    (hr2 : r ^ 2 * (5 * k ^ 2 + 11) = 5 * k ^ 2 - 4)
    (hρ2 : ρ ^ 2 * (k ^ 2 + 1) ^ 3 = (k ^ 2 + 4) ^ 3) (hl : RL1 k < R)
    (hm : 0 < m) (hm1 : m < 1) (hq : quartic (RL1 k / R) r ρ m = 0) :
    ∃ c5 c8, 0 ≤ c5 ∧ 0 < c8 ∧ reducedU k σ R c5 c8 = value (RL1 k / R) r ρ m := by
  have hD : 0 < r ^ 2 + m := by positivity
  have hF : 0 < r + m * ρ := by positivity
  have hE : 0 < 1 + 2 * m - m ^ 2 := by nlinarith
  have hM : 0 < 1 + m ^ 2 := by positivity
  have hL1 : 0 < RL1 k := by unfold RL1; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = r * (r + m * ρ) / (r ^ 2 + m) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (r + m * ρ) / (ρ * (r ^ 2 + m)) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hv0 : 0 < v := by rw [hv]; positivity
  have huv : u = r * ρ * v := by rw [hu, hv]; field_simp
  obtain ⟨P, hP⟩ : ∃ P, P = 1 - RL1 k / R * (2 * u - u ^ 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 - RL1 k / R * ρ ^ 2 * (2 * v - v ^ 2) := ⟨_, rfl⟩
  have hl1 : RL1 k / R < 1 := (div_lt_one hR).mpr hl
  have hl0 : 0 < RL1 k / R := by positivity
  have hP0 : 0 < P := by rw [hP]; nlinarith [sq_nonneg (u - 1)]
  have hPQ := quartic_root hr hρ hm hu hv hP hQ hq
  obtain ⟨w, hw⟩ : ∃ w, w = (1 + 2 * m - m ^ 2) / ((1 + m ^ 2) * (8 * R ^ 2 * P)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  refine ⟨(k ^ 2 + 4) ^ 4 / k ^ 2 * v ^ 2 * w / σ, w, by positivity, hw0, ?_⟩
  have hwP : 8 * R ^ 2 * P * w = (1 + 2 * m - m ^ 2) / (1 + m ^ 2) := by
    rw [hw]; field_simp
  have hwQ : 8 * R ^ 2 * Q * w = (m ^ 2 + 2 * m - 1) / (1 + m ^ 2) := by
    rw [hw]; field_simp; linarith
  have h5k : 0 < 5 * k ^ 2 - 4 := by rw [← hr2]; positivity
  have hμ : mu k * ((k ^ 2 + 4) ^ 4 * v ^ 2) = (k ^ 2 + 1) ^ 4 * u ^ 2 := by
    rw [huv, mu, ← hr2, show (k ^ 2 + 4) ^ 4 = (k ^ 2 + 4) * (k ^ 2 + 4) ^ 3 by ring, ← hρ2]
    field_simp
  have s1 : √(σ * mu k * ((k ^ 2 + 4) ^ 4 / k ^ 2 * v ^ 2 * w / σ) * w)
      = (k ^ 2 + 1) ^ 2 / k * u * w := by
    rw [show σ * mu k * ((k ^ 2 + 4) ^ 4 / k ^ 2 * v ^ 2 * w / σ) * w
        = ((k ^ 2 + 1) ^ 2 / k * u * w) ^ 2 by
      rw [show ((k ^ 2 + 1) ^ 2 / k * u * w) ^ 2 = ((k ^ 2 + 1) ^ 4 * u ^ 2) * w ^ 2 / k ^ 2 by
        ring, ← hμ]
      field_simp]
    exact Real.sqrt_sq (by positivity)
  have s2 : √(σ * ((k ^ 2 + 4) ^ 4 / k ^ 2 * v ^ 2 * w / σ) * w)
      = (k ^ 2 + 4) ^ 2 / k * v * w := by
    rw [show σ * ((k ^ 2 + 4) ^ 4 / k ^ 2 * v ^ 2 * w / σ) * w
        = ((k ^ 2 + 4) ^ 2 / k * v * w) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  have t1 : 8 * R * w + 1 / R + 8 * σ * mu k / (k ^ 2 + 1)
        * ((k ^ 2 + 4) ^ 4 / k ^ 2 * v ^ 2 * w / σ)
        - 16 * ((k ^ 2 + 1) / k) * ((k ^ 2 + 1) ^ 2 / k * u * w)
      = 2 * (1 + m) / ((1 + m ^ 2) * R) := by
    have e1 : 8 * σ * mu k / (k ^ 2 + 1) * ((k ^ 2 + 4) ^ 4 / k ^ 2 * v ^ 2 * w / σ)
        = 8 * RL1 k * u ^ 2 * w := by
      rw [show 8 * σ * mu k / (k ^ 2 + 1) * ((k ^ 2 + 4) ^ 4 / k ^ 2 * v ^ 2 * w / σ)
        = 8 / (k ^ 2 + 1) * (mu k * ((k ^ 2 + 4) ^ 4 * v ^ 2)) / k ^ 2 * w by field_simp, hμ, RL1]
      field_simp
    have e2 : 16 * ((k ^ 2 + 1) / k) * ((k ^ 2 + 1) ^ 2 / k * u * w) = 16 * RL1 k * u * w := by
      rw [RL1]; field_simp
    have e3 : 8 * R * w + 1 / R + 8 * RL1 k * u ^ 2 * w - 16 * RL1 k * u * w
        = 1 / R + (8 * R ^ 2 * P * w) / R := by rw [hP]; field_simp; ring
    rw [e1, e2, e3, hwP]; field_simp; ring
  have t2 : 8 * R * w + 1 / R + 8 * σ / (k ^ 2 + 4)
        * ((k ^ 2 + 4) ^ 4 / k ^ 2 * v ^ 2 * w / σ)
        - 16 * ((k ^ 2 + 4) / k) * ((k ^ 2 + 4) ^ 2 / k * v * w)
      = m * (2 * (1 + m) / ((1 + m ^ 2) * R)) := by
    have e0 : RL1 k * ρ ^ 2 = (k ^ 2 + 4) ^ 3 / k ^ 2 := by rw [RL1, ← hρ2]; ring
    have e3 : 8 * R * w + 1 / R + 8 * (RL1 k * ρ ^ 2) * v ^ 2 * w - 16 * (RL1 k * ρ ^ 2) * v * w
        = 1 / R + (8 * R ^ 2 * Q * w) / R := by rw [hQ]; field_simp; ring
    have e4 : 1 / R + (m ^ 2 + 2 * m - 1) / (1 + m ^ 2) / R
        = m * (2 * (1 + m) / ((1 + m ^ 2) * R)) := by field_simp; ring
    rw [← e4, ← hwQ, ← e3, e0]; field_simp
  rw [reducedU, s1, s2, t1, t2, ← value_root hm hm1 hr hu hP hq, hw]
  field_simp
  ring

lemma root_exists {l r ρ : ℝ} (hl : 0 < l) (hr : 0 < r) (hr1 : r < 1) (hκ : 1 < r * ρ)
    (h0 : l * (r ^ 2 + 2 * r * ρ - 1) < 2 * r ^ 2) :
    ∃ m, 0 < m ∧ m < 1 ∧ quartic l r ρ m = 0 := by
  have hρ1 : 1 < ρ := by nlinarith
  have q0 : 0 < quartic l r ρ 0 := by
    have : quartic l r ρ 0 = r ^ 2 * (2 * r ^ 2 - l * (r ^ 2 + 2 * r * ρ - 1)) := by
      rw [quartic]; ring
    rw [this]; apply mul_pos (by positivity); linarith
  have q1 : quartic l r ρ 1 < 0 := by
    have : quartic l r ρ 1
        = -(2 * l * (r + ρ) * ((1 - r) ^ 3 + (ρ - 1) * (3 * r ^ 2 + 1))) := by
      rw [quartic]; ring
    rw [this]
    have h1 : 0 < 1 - r := by linarith
    have h2 : 0 < ρ - 1 := by linarith
    have : 0 < 2 * l * (r + ρ) * ((1 - r) ^ 3 + (ρ - 1) * (3 * r ^ 2 + 1)) := by positivity
    linarith
  have hc : ContinuousOn (quartic l r ρ) (Set.Icc 0 1) := by
    unfold quartic; fun_prop
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc' zero_le_one hc ⟨q1.le, q0.le⟩
  refine ⟨m, lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_, hm0⟩
  · rintro rfl; exact q0.ne' hm0
  · rintro rfl; exact q1.ne hm0

lemma sos_sub_nonneg {k σ R : ℝ} : sosBounds k σ R ⊆ nonnegBounds k σ R := by
  rintro U ⟨c, b, a, n, q, h⟩
  exact ⟨c, b, a, fun x => by rw [h x]; positivity⟩

lemma params {k : ℝ} (hk : 0 < k) (hreg : (5 * k ^ 2 + 11) * RL1 k < (5 * k ^ 2 - 4) * RL2 k) :
    0 < 5 * k ^ 2 - 4 ∧ 0 < rr k ∧ rr k < 1 ∧ 0 < rho k ∧ 1 < rr k * rho k ∧
    rr k ^ 2 * (5 * k ^ 2 + 11) = 5 * k ^ 2 - 4 ∧
    rho k ^ 2 * (k ^ 2 + 1) ^ 3 = (k ^ 2 + 4) ^ 3 ∧
    Rprime k = RL1 k * (1 / 2 + rho k / rr k - 1 / (2 * rr k ^ 2)) := by
  have h1 : 0 < RL1 k := by unfold RL1; positivity
  have h2 : 0 < RL2 k := by unfold RL2; positivity
  have h5 : 0 < 5 * k ^ 2 - 4 := by
    by_contra h
    have : (5 * k ^ 2 - 4) * RL2 k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
    have : 0 < (5 * k ^ 2 + 11) * RL1 k := by positivity
    linarith
  have r0 : 0 < rr k := Real.sqrt_pos.mpr (by positivity)
  have p0 : 0 < rho k := Real.sqrt_pos.mpr (by positivity)
  have r2 : rr k ^ 2 = (5 * k ^ 2 - 4) / (5 * k ^ 2 + 11) := Real.sq_sqrt (by positivity)
  have p2 : rho k ^ 2 = RL2 k / RL1 k := Real.sq_sqrt (by positivity)
  have r2' : rr k ^ 2 * (5 * k ^ 2 + 11) = 5 * k ^ 2 - 4 := by rw [r2]; field_simp
  have p2' : rho k ^ 2 * RL1 k = RL2 k := by rw [p2]; field_simp
  refine ⟨h5, r0, ?_, p0, ?_, r2', ?_, ?_⟩
  · by_contra h
    have h1 : 1 ≤ rr k ^ 2 := one_le_pow₀ (not_lt.mp h)
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 5 * k ^ 2 + 11)]
  · have : 1 < (rr k * rho k) ^ 2 := by
      rw [mul_pow, r2, p2, div_mul_div_comm, one_lt_div (by positivity)]; exact hreg
    nlinarith [mul_pos r0 p0]
  · rw [p2, RL1, RL2]; field_simp
  · have hs : √((11 + 5 * k ^ 2) / (5 * k ^ 2 - 4) * RL1 k * RL2 k)
        = RL1 k * (rho k / rr k) := by
      rw [show (11 + 5 * k ^ 2) / (5 * k ^ 2 - 4) * RL1 k * RL2 k
          = (RL1 k * (rho k / rr k)) ^ 2 by
        rw [mul_pow, div_pow, r2, p2]; field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    rw [Rprime, hs, r2]; field_simp; ring

/-- **Main theorem.** In the last regime of the HK8 model, for every Prandtl number, the quartic has
a root in `(0,1)`, and at any such root `value` is the least upper bound certified by quadratic
auxiliary functions, whether one asks for sums of squares or for nonnegativity, and it is also the
minimum of the reduced two-variable problem of Appendix D. -/
theorem main {k σ R : ℝ} (hk : 0 < k) (hσ : 0 < σ)
    (hreg : (5 * k ^ 2 + 11) * RL1 k < (5 * k ^ 2 - 4) * RL2 k) (hR : Rprime k < R) :
    (∃ m, 0 < m ∧ m < 1 ∧ quartic (RL1 k / R) (rr k) (rho k) m = 0) ∧
    ∀ m, 0 < m → m < 1 → quartic (RL1 k / R) (rr k) (rho k) m = 0 →
      IsLeast (sosBounds k σ R) (value (RL1 k / R) (rr k) (rho k) m) ∧
      IsLeast (nonnegBounds k σ R) (value (RL1 k / R) (rr k) (rho k) m) ∧
      IsLeast {U | ∃ c5 c8, 0 ≤ c5 ∧ 0 < c8 ∧ U = reducedU k σ R c5 c8}
        (value (RL1 k / R) (rr k) (rho k) m) := by
  obtain ⟨h5, r0, r1, p0, hκ, r2, p2, hRp⟩ := params hk hreg
  have hL1 : 0 < RL1 k := by unfold RL1; positivity
  have hfac : 1 < 1 / 2 + rho k / rr k - 1 / (2 * rr k ^ 2) := by
    rw [show 1 / 2 + rho k / rr k - 1 / (2 * rr k ^ 2)
      = (rr k ^ 2 + 2 * (rr k * rho k) - 1) / (2 * rr k ^ 2) by field_simp,
      one_lt_div (by positivity)]
    nlinarith
  have hl : RL1 k < R := by
    have := mul_lt_mul_of_pos_left hfac hL1
    rw [← hRp] at this; linarith
  have hR0 : 0 < R := hL1.trans hl
  constructor
  · apply root_exists (by positivity) r0 r1 hκ
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR0]
    have : RL1 k * (rr k ^ 2 + 2 * rr k * rho k - 1) = Rprime k * (2 * rr k ^ 2) := by
      rw [hRp]; field_simp
    rw [this]; nlinarith [mul_lt_mul_of_pos_right hR (by positivity : 0 < 2 * rr k ^ 2)]
  · intro m hm hm1 hq
    have hlow : value (RL1 k / R) (rr k) (rho k) m ∈ lowerBounds (nonnegBounds k σ R) := by
      rintro U ⟨c, b, a, h⟩
      exact lower_bound hk hR0 r0 p0 r2 p2 hκ hm h
    obtain ⟨c5, c8, h5', h8, hv⟩ := attained hk hσ hR0 r0 p0 r2 p2 hl hm hm1 hq
    have hs : value (RL1 k / R) (rr k) (rho k) m ∈ sosBounds k σ R := by
      rw [← hv]; exact reduced_feasible hk hσ hR0 h5 h5' h8
    refine ⟨⟨hs, fun U hU => hlow (sos_sub_nonneg hU)⟩, ⟨sos_sub_nonneg hs, hlow⟩,
      ⟨⟨c5, c8, h5', h8, hv.symm⟩, ?_⟩⟩
    rintro U ⟨c5', c8', h1, h2, rfl⟩
    exact hlow (sos_sub_nonneg (reduced_feasible hk hσ hR0 h5 h1 h2))

/-- The regime condition is the paper's `k > k'` written as a polynomial inequality. -/
theorem regime_iff {k : ℝ} (hk : 0 < k) :
    (5 * k ^ 2 + 11) * RL1 k < (5 * k ^ 2 - 4) * RL2 k ↔
      0 < 30 * (k ^ 2) ^ 3 + 144 * (k ^ 2) ^ 2 + 90 * k ^ 2 - 267 := by
  have : (5 * k ^ 2 - 4) * RL2 k - (5 * k ^ 2 + 11) * RL1 k
      = (30 * (k ^ 2) ^ 3 + 144 * (k ^ 2) ^ 2 + 90 * k ^ 2 - 267) / k ^ 2 := by
    rw [RL1, RL2]; field_simp; ring
  rw [← sub_pos, this, div_pos_iff_of_pos_right (by positivity)]

/-- **Third regime.** For every `k > 0` and `R > (R_{L₁} + R_{L₂})/2`, no quadratic auxiliary function
certifies anything below the paper's bound (49). The paper proves that (49) is attained when
`k ≤ k'`. -/
theorem third_regime {k σ R : ℝ} (hk : 0 < k) (hR : (RL1 k + RL2 k) / 2 < R) :
    3 - 2 * RL1 k / R + 1 / R * (RL1 k - RL2 k + √2 * √((R - RL1 k) ^ 2 + (R - RL2 k) ^ 2))
      ∈ lowerBounds (nonnegBounds k σ R) := by
  rintro U ⟨c, b, a, h⟩
  have hL1 : 0 < RL1 k := by unfold RL1; positivity
  have hL12 : RL1 k < RL2 k := by
    unfold RL1 RL2
    apply div_lt_div_of_pos_right _ (by positivity)
    exact pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  have hR0 : 0 < R := by linarith
  set P := R - RL1 k with hP
  set Q := R - RL2 k with hQ
  have hP0 : 0 < P := by linarith
  have hPQ : 0 < P + Q := by linarith
  have hPQ' : 0 < P - Q := by linarith
  obtain ⟨n, hn, hn2, hn0⟩ : ∃ n, n = √2 * √(P ^ 2 + Q ^ 2) ∧ n ^ 2 = 2 * (P ^ 2 + Q ^ 2) ∧ 0 < n :=
    ⟨_, rfl, by rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)],
      by positivity⟩
  rw [← hn]
  have hnQ : 0 < n + 2 * Q := by
    by_contra hc
    have h1 : n ≤ -2 * Q := by linarith
    nlinarith [mul_pos hPQ hPQ', mul_self_le_mul_self hn0.le h1]
  have hnP : 0 < n + 2 * P := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (n + 2 * Q) / (n + 2 * P) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have key : 2 * (1 + m) * (P + m * Q) = (1 + m ^ 2) * (P + Q + n) := by
    rw [hm]; field_simp
    linear_combination (-2 * n - 2 * P - 2 * Q) * hn2
  have hM : 0 < 1 + m ^ 2 := by positivity
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (P + m * Q) / (1 + m ^ 2) := ⟨_, rfl⟩
  have hτ1 : (1 + m ^ 2) * τ = P + m * Q := by rw [hτ]; field_simp
  have hτ0 : 0 ≤ τ := by
    have : 0 < (1 + m ^ 2) * (P + Q + n) := by positivity
    have h2 : 0 < P + m * Q := by
      by_contra hc
      have : 2 * (1 + m) * (P + m * Q) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hc)
      linarith
    rw [hτ]; positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X ^ 2 = 8 * τ / (k ^ 2 + 1) ^ 2 :=
    ⟨√(8 * τ / (k ^ 2 + 1) ^ 2), Real.sq_sqrt (by positivity)⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y ^ 2 = 8 * τ * m / (k ^ 2 + 4) ^ 2 :=
    ⟨√(8 * τ * m / (k ^ 2 + 4) ^ 2), Real.sq_sqrt (by positivity)⟩
  have hX' : (k ^ 2 + 1) ^ 2 * X ^ 2 = 8 * τ := by rw [hX]; field_simp
  have hY' : (k ^ 2 + 4) ^ 2 * Y ^ 2 = 8 * τ * m := by rw [hY]; field_simp
  have hav := averaged hk h X 0 Y ((k ^ 2 + 1) ^ 2 / k * X) τ (-((k ^ 2 + 4) ^ 2 / k * Y)) 0
    (τ * m / 2)
  obtain ⟨-, -, -, r4, r5, r6, -, -⟩ := relations hk h
  have K8 : 2 * (k ^ 2 + 1) ^ 5 / k ^ 2 * X ^ 2 - 2 * R * (k ^ 2 + 1) ^ 2 * X ^ 2
      + 2 * (k ^ 2 + 4) ^ 5 / k ^ 2 * Y ^ 2 - 2 * R * (k ^ 2 + 4) ^ 2 * Y ^ 2
      + 16 * τ ^ 2 + 16 * τ ^ 2 * m ^ 2 = 0 := by
    have e1 : 2 * (k ^ 2 + 1) ^ 5 / k ^ 2 * X ^ 2
        = 2 * RL1 k * ((k ^ 2 + 1) ^ 2 * X ^ 2) := by rw [RL1]; field_simp
    have e2 : 2 * (k ^ 2 + 4) ^ 5 / k ^ 2 * Y ^ 2
        = 2 * RL2 k * ((k ^ 2 + 4) ^ 2 * Y ^ 2) := by rw [RL2]; field_simp
    rw [e1, e2]
    linear_combination (2 * RL1 k - 2 * R) * hX' + (2 * RL2 k - 2 * R) * hY' + 16 * τ * hτ1
  have hfin : 0 ≤ U - 1 - 1 / R * (2 * τ + 2 * τ * m) := by
    rw [r4, r5, r6] at hav
    refine hav.trans_eq ?_
    linear_combination (norm := skip) a 3 3 * K8 - b 4 / 2 * hX' - b 7 * hY'
    field_simp
    ring
  have : 1 / R * (2 * τ + 2 * τ * m) = 1 / R * (P + Q + n) := by
    congr 1
    apply mul_left_cancel₀ hM.ne'
    rw [← key, ← hτ1]; ring
  rw [this] at hfin
  have : 3 - 2 * RL1 k / R + 1 / R * (RL1 k - RL2 k + n) = 1 + 1 / R * (P + Q + n) := by
    rw [hP, hQ]; field_simp; ring
  rw [this]; linarith

end HK8

#print axioms HK8.main
#print axioms HK8.regime_iff
#print axioms HK8.third_regime
