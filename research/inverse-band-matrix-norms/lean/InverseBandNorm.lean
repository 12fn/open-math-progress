import Mathlib

/-
The largest row sum of the inverse of a positive definite band matrix, compared with its spectral norm.
The question is a conjecture of S. Demko (J. Approx. Theory 48 (1986) 207-212).

`InverseBandNorm.no_constant`         : no `C` with `‖A⁻¹‖_∞ ≤ C ‖A⁻¹‖₂` for all tridiagonal positive definite matrices.
`InverseBandNorm.exponent`            : the exponent 5/4 of `‖A⁻¹‖₂` cannot be lowered, with any power of `‖A‖₂`.
`InverseBandNorm.exponent_normalized` : the same for matrices with `‖A‖₂ = 1`.
`InverseBandNorm.isLUB_tridiagonal`   : the least upper bound of the ratio for `n × n` matrices is `(1 + √n) / 2`.
`InverseBandNorm.demko`               : the inequality with the exponents 1/4 and 5/4 and the constant `2 √k`.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace InverseBandNorm

/-- The norm `‖A‖_∞`: the largest sum of absolute values in a row. -/
noncomputable def rowNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ⨆ i, ∑ j, |A i j|

/-- The spectral norm `‖A‖₂`: the norm of `A` as an operator on Euclidean space. -/
noncomputable def specNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖

/-- Only the diagonal and its two neighbours can have entries other than zero. -/
def Tridiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → A i j = 0

section general
variable {n : ℕ}

lemma row_le (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ∑ j, |A i j| ≤ rowNorm A :=
  le_ciSup (f := fun i => ∑ j, |A i j|) (Set.finite_range _).bddAbove i

lemma specNorm_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ specNorm A := norm_nonneg _

/-- squared length -/
def sq (x : Fin n → ℝ) : ℝ := x ⬝ᵥ x

lemma sq_eq (x : Fin n → ℝ) : sq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [sq, dotProduct, pow_two]

lemma sq_nonneg' (x : Fin n → ℝ) : 0 ≤ sq x := by rw [sq_eq]; positivity

lemma cs (x y : Fin n → ℝ) : (x ⬝ᵥ y) ^ 2 ≤ sq x * sq y := by
  have := Finset.sum_mul_sq_le_sq_mul_sq univ x y
  simpa [sq, dotProduct, pow_two] using this

lemma sq_mulVec_le (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : sq (A *ᵥ x) ≤ specNorm A ^ 2 * sq x := by
  rw [sq_eq, sq_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 x)) 2

lemma specNorm_le {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, sq (A *ᵥ x) ≤ c ^ 2 * sq x) :
    specNorm A ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have := h x.ofLp
  rw [sq_eq, sq_eq, ← mul_pow] at this
  exact le_of_sq_le_sq this (by positivity)

lemma form_le (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : x ⬝ᵥ A *ᵥ x ≤ specNorm A * sq x := by
  have h1 := cs x (A *ᵥ x)
  have h2 := sq_mulVec_le A x
  have h3 := sq_nonneg' x
  have h4 := specNorm_nonneg A
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- For a symmetric matrix the form can be turned around. -/
lemma dot_symm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (x y : Fin n → ℝ) :
    x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]

/-- `‖P x‖² ≤ ‖P‖ ⟨P x, x⟩` for positive semidefinite `P`. -/
lemma sq_le_form {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (x : Fin n → ℝ) :
    sq (P *ᵥ x) ≤ specNorm P * (x ⬝ᵥ P *ᵥ x) := by
  have hs : P.IsSymm := by simpa [IsSymm, IsHermitian] using hP.1
  have hN := specNorm_nonneg P
  have q : ∀ y, 0 ≤ y ⬝ᵥ P *ᵥ y := fun y => by simpa using hP.dotProduct_mulVec_nonneg y
  rcases hN.eq_or_lt with h0 | h0
  · have := sq_mulVec_le P x
    rw [← h0] at this ⊢; simpa using this
  · have h := q (specNorm P • x - P *ᵥ x)
    have h2 := form_le P (P *ᵥ x)
    have e1 : x ⬝ᵥ P *ᵥ (P *ᵥ x) = sq (P *ᵥ x) := by rw [dot_symm hs]; rfl
    have e2 : (P *ᵥ x) ⬝ᵥ P *ᵥ x = sq (P *ᵥ x) := rfl
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, e1, e2] at h
    have : 0 ≤ specNorm P * (specNorm P * (x ⬝ᵥ P *ᵥ x) - sq (P *ᵥ x)) := by nlinarith
    nlinarith [nonneg_of_mul_nonneg_right this h0]

/-- The bound that holds for every positive semidefinite matrix. -/
theorem rowNorm_le_of_posSemidef {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    rowNorm P ≤ (1 + √n) / 2 * specNorm P := by
  have hN := specNorm_nonneg P
  refine Real.iSup_le (fun i => ?_) (by positivity)
  set N := specNorm P
  let ε : Fin n → ℝ := fun j => if 0 ≤ P i j then 1 else -1
  have hε : ∀ j, ε j = 1 ∨ ε j = -1 := fun j => by dsimp [ε]; split_ifs <;> simp
  have h1 : ∑ j, |P i j| = (P *ᵥ ε) i := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [ε]; split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have h2 : sq ε = n := by
    have : ∀ j, ε j * ε j = 1 := fun j => by rcases hε j with h | h <;> simp [h]
    simp [sq, dotProduct, this]
  have h3 := sq_le_form hP ε
  have h4 : sq ((2 : ℝ) • (P *ᵥ ε) - N • ε) ≤ N ^ 2 * n := by
    have e : (P *ᵥ ε) ⬝ᵥ ε = ε ⬝ᵥ P *ᵥ ε := dotProduct_comm _ _
    have : sq ((2 : ℝ) • (P *ᵥ ε) - N • ε) = 4 * sq (P *ᵥ ε) - 4 * N * (ε ⬝ᵥ P *ᵥ ε) + N ^ 2 * sq ε := by
      simp only [sq, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, e]; ring
    rw [this, h2]; nlinarith
  have h5 : (2 * (P *ᵥ ε) i - N * ε i) ^ 2 ≤ N ^ 2 * n := by
    refine le_trans ?_ h4
    have := Finset.single_le_sum (f := fun j => (2 * (P *ᵥ ε) j - N * ε j) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    simpa [sq, dotProduct, pow_two] using this
  have h6 : 2 * (P *ᵥ ε) i - N * ε i ≤ N * √n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h7 : N * ε i ≤ N := by rcases hε i with h | h <;> rw [h] <;> linarith
  rw [h1]; linarith

/-- How a lower bound for `‖A⁻¹‖_∞` is found: a vector `u` with a large entry and `A u` bounded by `b`. -/
lemma le_rowNorm_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (u : Fin n → ℝ) {b : ℝ}
    (h : ∀ j, |(A *ᵥ u) j| ≤ b) (i : Fin n) : u i ≤ rowNorm A⁻¹ * b := by
  have hu : A⁻¹ *ᵥ (A *ᵥ u) = u := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).1 hA.isUnit), one_mulVec]
  have hb : 0 ≤ b := (abs_nonneg _).trans (h i)
  calc u i = ∑ j, A⁻¹ i j * (A *ᵥ u) j := (congrFun hu i).symm
    _ ≤ ∑ j, |A⁻¹ i j| * b := by
        refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
    _ = (∑ j, |A⁻¹ i j|) * b := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (row_le _ i) hb

/-- If `A ≥ e` as a form, then `‖A⁻¹‖₂ ≤ 1 / e`. -/
lemma specNorm_inv_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {e : ℝ} (he : 0 < e)
    (h : ∀ x, e * sq x ≤ x ⬝ᵥ A *ᵥ x) : specNorm A⁻¹ ≤ 1 / e := by
  refine specNorm_le (by positivity) fun x => ?_
  have hu : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA.isUnit), one_mulVec]
  set y := A⁻¹ *ᵥ x
  have h1 := h y
  rw [hu] at h1
  have h2 := cs y x
  have h3 := sq_nonneg' y
  have h4 := sq_nonneg' x
  rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  rcases h3.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using h4
  · have : (e * sq y) ^ 2 ≤ sq y * sq x := (pow_le_pow_left₀ (by positivity) h1 2).trans h2
    nlinarith

end general

section family

/-- The numbers `s, 1, 1, 1, …`. -/
def co (s : ℝ) (k : ℕ) : ℝ := if k = 0 then s else 1

/-- The rows of `B` are the forms `s x₀ - x₁`, `x₁ - x₂`, `x₂ - x₃`, …. -/
def B (L : ℕ) (s : ℝ) : Matrix (Fin L) (Fin (L + 1)) ℝ :=
  fun k j => if (j : ℕ) = k then co s k else if (j : ℕ) = k + 1 then -1 else 0

/-- The matrix of the form `(s x₀ - x₁)² + (x₁ - x₂)² + … + (x_{L-1} - x_L)² + e |x|²`. -/
noncomputable def A (L : ℕ) (s e : ℝ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  (B L s)ᵀ * B L s + e • (1 : Matrix _ _ ℝ)

variable {L : ℕ} {s e : ℝ}

lemma tridiagonal_A : Tridiagonal (A L s e) := by
  intro i j hij
  have : i ≠ j := by rintro rfl; omega
  simp only [A, Matrix.add_apply, Matrix.smul_apply, one_apply_ne this, smul_zero, add_zero, mul_apply, transpose_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [B]
  split_ifs <;> first | omega | simp

lemma A_mulVec (x : Fin (L + 1) → ℝ) : A L s e *ᵥ x = (B L s)ᵀ *ᵥ (B L s *ᵥ x) + e • x := by
  simp [A, add_mulVec, smul_mulVec, mulVec_mulVec]

lemma A_form (x : Fin (L + 1) → ℝ) : x ⬝ᵥ A L s e *ᵥ x = sq (B L s *ᵥ x) + e * sq x := by
  rw [A_mulVec, dotProduct_add, dotProduct_smul, dotProduct_mulVec, vecMul_transpose]; rfl

lemma A_symm : (A L s e).IsSymm := by simp [IsSymm, A, transpose_mul]

lemma posDef_A (he : 0 < e) : (A L s e).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (by simpa [IsSymm, IsHermitian] using A_symm) fun x hx => ?_
  rw [star_trivial, A_form]
  have h1 := sq_nonneg' (B L s *ᵥ x)
  have h2 : 0 < sq x := by
    rw [sq_eq]
    have : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (L + 1))) ≠ 0 := by simpa using hx
    positivity
  positivity

lemma specNorm_inv_A (he : 0 < e) : specNorm (A L s e)⁻¹ ≤ 1 / e := by
  refine specNorm_inv_le (posDef_A he) he fun x => ?_
  rw [A_form]; linarith [sq_nonneg' (B L s *ᵥ x)]

lemma B_mulVec (x : ℕ → ℝ) (k : Fin L) : (B L s *ᵥ fun j => x j) k = co s k * x k - x (k + 1) := by
  have h : ∀ j : Fin (L + 1), B L s k j * x j =
      (if j = k.castSucc then co s k * x k else 0) + (if j = k.succ then -x (k + 1) else 0) := by
    intro j
    simp only [B, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs with h1 h2 h2 <;> first | omega | simp [*]
  simp only [mulVec, dotProduct, h, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, if_true]
  ring

lemma BT_mulVec (f : ℕ → ℝ) (hf : f L = 0) (i : Fin (L + 1)) :
    ((B L s)ᵀ *ᵥ fun k => f k) i = co s i * f i - if (i : ℕ) = 0 then 0 else f (i - 1) := by
  have h : ∀ k : Fin L, (B L s)ᵀ i k * f k =
      (fun k : ℕ => (if k = i then co s i * f i else 0) + (if k + 1 = i then -f (i - 1) else 0)) k := by
    intro k
    simp only [B, transpose_apply]
    rcases eq_or_ne (k : ℕ) i with h1 | h1
    · simp [h1]
    · rcases eq_or_ne ((k : ℕ) + 1) i with h2 | h2
      · simp [← h2]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun k _ => h k, Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    (if k = i then co s i * f i else 0) + (if k + 1 = i then -f (i - 1) else 0)) L, Finset.sum_add_distrib]
  have hi := i.2
  have s1 : ∑ k ∈ range L, (if k = (i : ℕ) then co s i * f i else 0) = co s i * f i := by
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have : (i : ℕ) = L := by simp at h; omega
      rw [this, hf, mul_zero]
  have s2 : ∑ k ∈ range L, (if k + 1 = (i : ℕ) then -f (i - 1) else 0) = -if (i : ℕ) = 0 then 0 else f (i - 1) := by
    split_ifs with h
    · rw [neg_zero]; exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
    · rw [Finset.sum_eq_single_of_mem ((i : ℕ) - 1) (by simp; omega) fun k _ hk => if_neg (by omega), if_pos (by omega)]
  rw [s1, s2]; ring

/-- `‖A‖₂ ≤ 4 + e` if `0 ≤ s ≤ 1`. -/
lemma specNorm_A_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (he : 0 < e) : specNorm (A L s e) ≤ 4 + e := by
  have hP : (A L s e).PosSemidef := (posDef_A he).posSemidef
  have key : ∀ x : Fin (L + 1) → ℝ, x ⬝ᵥ A L s e *ᵥ x ≤ (4 + e) * sq x := by
    intro x
    rw [A_form, add_mul]
    refine add_le_add_left ?_ _
    let y : ℕ → ℝ := fun j => if h : j < L + 1 then x ⟨j, h⟩ else 0
    have hy : x = fun j : Fin (L + 1) => y j := by ext j; simp only [y]; rw [dif_pos j.2]
    have h1 : sq (B L s *ᵥ x) = ∑ k ∈ range L, (co s k * y k - y (k + 1)) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => (co s k * y k - y (k + 1)) ^ 2)]
      rw [hy]; simp only [sq, dotProduct, B_mulVec]
      exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
    have h2 : sq x = ∑ k ∈ range (L + 1), y k ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => y k ^ 2)]
      rw [hy]; simp only [sq, dotProduct]
      exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm
    have h3 : ∑ k ∈ range L, y k ^ 2 ≤ sq x := by
      rw [h2, Finset.sum_range_succ]; linarith [sq_nonneg (y L)]
    have h4 : ∑ k ∈ range L, y (k + 1) ^ 2 ≤ sq x := by
      rw [h2, Finset.sum_range_succ']; linarith [sq_nonneg (y 0)]
    have h5 : ∑ k ∈ range L, (co s k * y k - y (k + 1)) ^ 2 ≤ ∑ k ∈ range L, (2 * y k ^ 2 + 2 * y (k + 1) ^ 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hc : 0 ≤ co s k ∧ co s k ≤ 1 := by unfold co; split_ifs <;> constructor <;> linarith
      have : (co s k * y k) ^ 2 ≤ y k ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hc.1 hc.2)
      nlinarith [sq_nonneg (co s k * y k + y (k + 1))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h5
    rw [h1]; linarith
  have hN := specNorm_nonneg (A L s e)
  by_contra hlt
  push Not at hlt
  have h1 : specNorm (A L s e) ≤ √(specNorm (A L s e) * (4 + e)) := by
    refine specNorm_le (by positivity) fun x => ?_
    rw [Real.sq_sqrt (by positivity), mul_assoc]
    exact (sq_le_form hP x).trans (mul_le_mul_of_nonneg_left (key x) hN)
  have h2 := pow_le_pow_left₀ hN h1 2
  rw [Real.sq_sqrt (by positivity)] at h2
  nlinarith

/-- `(1 + L s) / (1 + L s²)`: this is `‖v‖₁ ‖v‖_∞ / ‖v‖₂²` for the vector `v = (1, s, s, …, s)` in the kernel. -/
noncomputable def c (L : ℕ) (s : ℝ) : ℝ := (1 + L * s) / (1 + L * s ^ 2)

/-- The main estimate. -/
theorem lower (hs : 0 ≤ s) (hs1 : s ≤ 1) (he : 0 < e) :
    c L s / e ≤ rowNorm (A L s e)⁻¹ * (1 + e * (L * (L + 1) / 2)) := by
  set g := (1 - s) / (1 + L * s ^ 2) with hg
  have hD : 0 < 1 + L * s ^ 2 := by positivity
  have hg0 : 0 ≤ g := div_nonneg (by linarith) hD.le
  have hg1 : g ≤ 1 := by rw [hg, div_le_one hD]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (sq_nonneg s)]
  have e1 : g + c L s * s = 1 := by rw [hg, c]; field_simp; ring
  have e2 : c L s - s * (g * L) = 1 := by rw [hg, c]; field_simp; ring
  let w : ℕ → ℝ := fun j => g * (L * j - j * (j - 1) / 2)
  let u : ℕ → ℝ := fun j => if j = 0 then c L s / e else c L s * s / e + w j
  let f : ℕ → ℝ := fun k => -(g * (L - k))
  have hB : B L s *ᵥ (fun j => u j) = fun k : Fin L => f k := by
    ext k
    rw [B_mulVec]
    have h0 : ¬ (k : ℕ) + 1 = 0 := by omega
    rcases eq_or_ne (k : ℕ) 0 with h | h
    · simp only [u, w, f, co, h, if_true]; push_cast; ring
    · simp only [u, w, f, co, h, h0, if_false]; push_cast; ring
  have hu : ∀ j, |(A L s e *ᵥ fun j => u j) j| ≤ 1 + e * (L * (L + 1) / 2) := by
    intro j
    rw [A_mulVec, hB, Pi.add_apply, BT_mulVec f (by simp [f])]
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (j : ℕ) 0 with h | h
    · have : co s j * f j - (if (j : ℕ) = 0 then 0 else f (j - 1)) + e * u j = 1 := by
        simp only [h, co, f, u, if_true]; field_simp; push_cast; linarith
      rw [this, abs_one]; have : 0 ≤ e * (L * (L + 1) / 2 : ℝ) := by positivity
      linarith
    · have hj : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h1 : co s j * f j - (if (j : ℕ) = 0 then 0 else f (j - 1)) + e * u j = 1 + e * w j := by
        simp only [h, co, f, u, if_false, hj]; field_simp; linarith
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      have hj2 : (j : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      have h2 : 0 ≤ (L * j - j * (j - 1) / 2 : ℝ) := by nlinarith
      have h3 : (L * j - j * (j - 1) / 2 : ℝ) ≤ L * (L + 1) / 2 := by
        have a : (0 : ℝ) ≤ (L - j) * (L - j + 1) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have h4 : 0 ≤ w j := mul_nonneg hg0 h2
      have h5 : w j ≤ L * (L + 1) / 2 := (mul_le_of_le_one_left h2 hg1).trans h3
      rw [h1, abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left h5 he.le
      linarith
  simpa [u] using le_rowNorm_inv (posDef_A he) _ hu 0

end family

section main

lemma rowNorm_pos (L : ℕ) {s e : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (he : 0 < e) :
    0 < rowNorm (A L s e)⁻¹ ∧ 0 < specNorm (A L s e)⁻¹ := by
  have h1 : 0 < c L s / e := by unfold c; positivity
  have h2 := h1.trans_le (lower (L := L) hs hs1 he)
  have h3 : 0 < rowNorm (A L s e)⁻¹ := pos_of_mul_pos_left h2 (by positivity)
  exact ⟨h3, pos_of_mul_pos_right (h3.trans_le (rowNorm_le_of_posSemidef (posDef_A he).inv.posSemidef)) (by positivity)⟩

/-- `‖A⁻¹‖_∞ / ‖A⁻¹‖₂` is at least `c L s / (1 + e L (L + 1) / 2)`. -/
theorem lower_ratio (L : ℕ) {s e : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (he : 0 < e) :
    c L s ≤ rowNorm (A L s e)⁻¹ / specNorm (A L s e)⁻¹ * (1 + e * (L * (L + 1) / 2)) := by
  obtain ⟨h1, h2⟩ := rowNorm_pos L hs hs1 he
  have h3 := lower (L := L) hs hs1 he
  have h4 : rowNorm (A L s e)⁻¹ ≤ rowNorm (A L s e)⁻¹ / specNorm (A L s e)⁻¹ * (1 / e) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left (specNorm_inv_A he) h1.le
  have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  rw [mul_one_div, div_mul_eq_mul_div] at h5
  exact (div_le_div_iff_of_pos_right he).1 h5

/-- The best choice of `s`. -/
noncomputable def best (L : ℕ) : ℝ := 1 / (1 + √((L + 1 : ℕ) : ℝ))

lemma best_mem (L : ℕ) : 0 ≤ best L ∧ best L ≤ 1 := by
  unfold best
  exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Real.sqrt_nonneg ((L + 1 : ℕ) : ℝ)]⟩

lemma c_best (L : ℕ) : c L (best L) = (1 + √((L + 1 : ℕ) : ℝ)) / 2 := by
  have h := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (L + 1))
  have hq : 0 < √((L + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  unfold c best
  set q := √((L + 1 : ℕ) : ℝ)
  have hL : (L : ℝ) = q ^ 2 - 1 := by rw [h]; push_cast; ring
  have : 1 + (L : ℝ) * (1 / (1 + q)) ^ 2 = 2 * q / (1 + q) := by rw [hL]; field_simp; ring
  rw [this, hL]; field_simp; ring

/-- **In a bound by `n` and `‖A⁻¹‖₂` alone, a band structure gives nothing.** For every `n ≥ 1` the least upper bound of `‖A⁻¹‖_∞ / ‖A⁻¹‖₂` over all
*tridiagonal* positive definite `n × n` matrices is `(1 + √n) / 2`. -/
theorem isLUB_tridiagonal {n : ℕ} (hn : 0 < n) :
    IsLUB {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧ Tridiagonal A ∧ r = rowNorm A⁻¹ / specNorm A⁻¹}
      ((1 + √n) / 2) := by
  obtain ⟨L, rfl⟩ : ∃ L, n = L + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hs, hs1⟩ := best_mem L
  constructor
  · rintro r ⟨A, hA, -, rfl⟩
    exact div_le_of_le_mul₀ (specNorm_nonneg _) (by positivity) (rowNorm_le_of_posSemidef hA.inv.posSemidef)
  · intro M hM
    by_contra hlt
    push Not at hlt
    have mem : ∀ e : ℝ, 0 < e → rowNorm (A L (best L) e)⁻¹ / specNorm (A L (best L) e)⁻¹ ≤ M := fun e he =>
      hM ⟨_, posDef_A he, tridiagonal_A, rfl⟩
    have hM0 : 0 < M := by
      obtain ⟨h1, h2⟩ := rowNorm_pos L hs hs1 one_pos
      exact (div_pos h1 h2).trans_le (mem 1 one_pos)
    set m := (1 + √((L + 1 : ℕ) : ℝ)) / 2
    set K : ℝ := L * (L + 1) / 2
    have hK : 0 ≤ K := by positivity
    have he : 0 < (m - M) / (2 * (K * M + 1)) := div_pos (by linarith) (by positivity)
    have h1 := lower_ratio L hs hs1 he
    rw [c_best] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (mem _ he) (by positivity))
    have h3 : (m - M) / (2 * (K * M + 1)) * (K * M + 1) = (m - M) / 2 := by field_simp
    have h4 : M * (1 + (m - M) / (2 * (K * M + 1)) * K) =
      M + ((m - M) / (2 * (K * M + 1)) * (K * M + 1) - (m - M) / (2 * (K * M + 1))) := by ring
    rw [show M * (1 + (m - M) / (2 * (K * M + 1)) * (L * (L + 1) / 2)) = M * (1 + (m - M) / (2 * (K * M + 1)) * K) from rfl,
      h4, h3] at h2
    change m ≤ _ at h2
    linarith

/-- The same number is the least upper bound over all positive definite `n × n` matrices. -/
theorem isLUB_posDef {n : ℕ} (hn : 0 < n) :
    IsLUB {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧ r = rowNorm A⁻¹ / specNorm A⁻¹} ((1 + √n) / 2) := by
  constructor
  · rintro r ⟨A, hA, rfl⟩
    exact div_le_of_le_mul₀ (specNorm_nonneg _) (by positivity) (rowNorm_le_of_posSemidef hA.inv.posSemidef)
  · exact fun M hM => (isLUB_tridiagonal hn).2 fun r ⟨A, hA, _, h⟩ => hM ⟨A, hA, h⟩

lemma one_le_cond {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    1 ≤ specNorm A * specNorm A⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := norm_mul_le (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A) (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A⁻¹)
  rwa [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA.isUnit), map_one, norm_one] at h

/-- **The exponent 5/4 cannot be lowered**, whatever the constant `C` and whatever the power `α` of `‖A‖₂`. -/
theorem exponent (C α β : ℝ) (hβ : β < 5 / 4) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef ∧ Tridiagonal A ∧
      C * specNorm A ^ α * specNorm A⁻¹ ^ β < rowNorm A⁻¹ := by
  rcases eq_or_ne (α - β + 1) 0 with hab | hab
  · -- the homogeneous case
    set γ := max α 0 with hγ
    have hγ0 : 0 ≤ γ := le_max_right _ _
    have hγ1 : γ < 1 / 4 := max_lt (by linarith) (by norm_num)
    obtain ⟨L, hL1, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ 4 * |C| * 5 ^ γ < (L : ℝ) ^ (1 / 2 - 2 * γ) := by
      have t := (tendsto_rpow_atTop (show 0 < 1 / 2 - 2 * γ by linarith)).comp tendsto_natCast_atTop_atTop
      obtain ⟨L, h1, h2⟩ := ((Filter.eventually_ge_atTop 1).and (t.eventually_gt_atTop (4 * |C| * 5 ^ γ))).exists
      exact ⟨L, h1, h2⟩
    have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    obtain ⟨hs, hs1⟩ := best_mem L
    set e : ℝ := 2 / (L * (L + 1)) with he'
    have he : 0 < e := by positivity
    have he1 : e ≤ 1 := by rw [he', div_le_one (by positivity)]; nlinarith
    refine ⟨L + 1, A L (best L) e, posDef_A he, tridiagonal_A, ?_⟩
    obtain ⟨hR, hN⟩ := rowNorm_pos L hs hs1 he
    have h1 := lower_ratio L hs hs1 he
    have h2 := one_le_cond L.succ_pos (posDef_A (L := L) (s := best L) he)
    have h3 := specNorm_A_le (L := L) hs hs1 he
    have h4 := specNorm_inv_A (L := L) (s := best L) he
    have h0 := specNorm_nonneg (A L (best L) e)
    set a := specNorm (A L (best L) e)
    set N := specNorm (A L (best L) e)⁻¹
    set R := rowNorm (A L (best L) e)⁻¹
    have e1 : 1 + e * (L * (L + 1) / 2) = 2 := by rw [he']; field_simp; norm_num
    rw [e1, c_best] at h1
    have h5 : √L ≤ √((L + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have h6 : √L / 4 < R / N := by linarith
    have h7 : a * N ≤ 5 * (L : ℝ) ^ 2 := by
      have : 1 / e ≤ (L : ℝ) ^ 2 := by rw [he', one_div_div]; nlinarith
      exact mul_le_mul (by linarith) (h4.trans this) hN.le (by norm_num)
    have h8 : (a * N) ^ α ≤ 5 ^ γ * (L : ℝ) ^ (2 * γ) := by
      calc (a * N) ^ α ≤ (a * N) ^ γ := Real.rpow_le_rpow_of_exponent_le h2 (le_max_left _ _)
        _ ≤ (5 * (L : ℝ) ^ 2) ^ γ := Real.rpow_le_rpow (by linarith) h7 hγ0
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_mul (by positivity)]; norm_num
    have h9 : a ^ α * N ^ β = (a * N) ^ α * N := by
      rw [Real.mul_rpow h0 hN.le, show β = α + 1 by linarith, Real.rpow_add hN, Real.rpow_one, mul_assoc]
    have h10 : |C| * (5 ^ γ * (L : ℝ) ^ (2 * γ)) < √L / 4 := by
      have : √(L : ℝ) = (L : ℝ) ^ (1 / 2 - 2 * γ) * (L : ℝ) ^ (2 * γ) := by
        rw [← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]; congr 1; ring
      rw [this]
      have := mul_lt_mul_of_pos_right hL (show 0 < (L : ℝ) ^ (2 * γ) by positivity)
      linarith
    rw [mul_assoc, h9, ← mul_assoc, ← lt_div_iff₀ hN]
    calc C * (a * N) ^ α ≤ |C| * (a * N) ^ α := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (5 ^ γ * (L : ℝ) ^ (2 * γ)) := mul_le_mul_of_nonneg_left h8 (abs_nonneg C)
      _ < _ := h10.trans h6
  · -- otherwise 1 × 1 matrices are enough
    set p := α - β + 1
    have hC : 0 < |C| + 1 := by positivity
    set t : ℝ := (|C| + 1) ^ (-1 / p) with ht'
    have ht : 0 < t := by positivity
    have htp : t ^ p = 1 / (|C| + 1) := by
      rw [ht', ← Real.rpow_mul hC.le, div_mul_cancel₀ _ hab, Real.rpow_neg_one, one_div]
    have spec : ∀ x : ℝ, 0 < x → specNorm (x • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = x := fun x hx => by
      rw [specNorm, map_smul, map_one, norm_smul, norm_one, mul_one, Real.norm_of_nonneg hx.le]
    have inv : (t • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = t⁻¹ • 1 := by
      refine inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ ht.ne', one_smul, one_mul]
    refine ⟨1, t • 1, PosDef.one.smul ht, fun i j h => by omega, ?_⟩
    rw [inv, spec t ht, spec _ (by positivity)]
    have : rowNorm (t⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = t⁻¹ := by
      have h1 : ∀ i j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = 1 := fun i j => by
        rw [Subsingleton.elim i j, one_apply_eq]
      simp [rowNorm, h1, abs_of_pos ht]
    rw [this, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, mul_assoc, ← Real.rpow_add ht,
      show α + -β = p + -1 by simp only [p]; ring, Real.rpow_add ht, Real.rpow_neg_one, htp, ← mul_assoc]
    refine mul_lt_of_lt_one_left (by positivity) ?_
    rw [mul_one_div, div_lt_one hC]
    linarith [le_abs_self C]

/-- The same for matrices with `‖A‖₂ = 1`. So no function of `‖A‖₂` can help either. -/
theorem exponent_normalized (C β : ℝ) (hβ : β < 5 / 4) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef ∧ Tridiagonal A ∧ specNorm A = 1 ∧
      C * specNorm A⁻¹ ^ β < rowNorm A⁻¹ := by
  obtain ⟨n, A, hA, hT, h⟩ := exponent |C| (β - 1) β hβ
  have h0 := specNorm_nonneg A
  have h1 := specNorm_nonneg A⁻¹
  have hR : 0 < rowNorm A⁻¹ := lt_of_le_of_lt (by positivity) h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [rowNorm] at hR
    · exact hn
  have hc := one_le_cond hn hA
  have ha : 0 < specNorm A := lt_of_le_of_ne h0 fun h => by rw [← h, zero_mul] at hc; linarith
  set a := specNorm A
  have hinv : (a⁻¹ • A)⁻¹ = a • A⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ ha.ne', one_smul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA.isUnit)]
  have spec : ∀ (t : ℝ) (P : Matrix (Fin n) (Fin n) ℝ), 0 < t → specNorm (t • P) = t * specNorm P := fun t P ht => by
    rw [specNorm, map_smul, norm_smul, Real.norm_of_nonneg ht.le]; rfl
  have row : rowNorm (a • A⁻¹) = a * rowNorm A⁻¹ := by
    simp only [rowNorm, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha, ← Finset.mul_sum]
    exact (Real.mul_iSup_of_nonneg ha.le _).symm
  refine ⟨n, a⁻¹ • A, hA.smul (inv_pos.2 ha), fun i j hij => by simp [hT i j hij], ?_, ?_⟩
  · rw [spec _ _ (inv_pos.2 ha)]; exact inv_mul_cancel₀ ha.ne'
  · rw [hinv, spec _ _ ha, row, Real.mul_rpow ha.le h1]
    have e : a ^ β = a * a ^ (β - 1) := by
      rw [mul_comm, ← Real.rpow_add_one ha.ne', sub_add_cancel]
    calc C * (a ^ β * specNorm A⁻¹ ^ β) ≤ |C| * (a ^ β * specNorm A⁻¹ ^ β) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = a * (|C| * a ^ (β - 1) * specNorm A⁻¹ ^ β) := by rw [e]; ring
      _ < _ := mul_lt_mul_of_pos_left h ha

/-- **The conjecture is false**: no constant `C` satisfies `‖A⁻¹‖_∞ ≤ C ‖A⁻¹‖₂` for all tridiagonal positive definite
matrices. -/
theorem no_constant (C : ℝ) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef ∧ Tridiagonal A ∧ C * specNorm A⁻¹ < rowNorm A⁻¹ := by
  simpa using exponent C 0 1 (by norm_num)

end main
section demko
variable {n : ℕ}

/-- If a trigonometric polynomial of degree one stays between `0` and `M`, its slope at `0` is controlled. -/
lemma slope {c₀ α β M : ℝ} (h : ∀ θ : ℝ, 0 ≤ c₀ + α * Real.cos θ + β * Real.sin θ ∧
    c₀ + α * Real.cos θ + β * Real.sin θ ≤ M) : β ^ 2 ≤ (c₀ + α) * M := by
  rcases eq_or_ne (α ^ 2 + β ^ 2) 0 with h0 | h0
  · have hb : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have h1 := h 0
    simp only [hb, Real.cos_zero, zero_mul, add_zero, mul_one] at h1
    rw [hb]; nlinarith
  · have hp : 0 < α ^ 2 + β ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set r := √(α ^ 2 + β ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 hp
    have hr2 : r ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt hp.le
    have hz : ‖(⟨α, β⟩ : ℂ)‖ = r := by
      rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
    have hz0 : (⟨α, β⟩ : ℂ) ≠ 0 := by rw [← norm_ne_zero_iff, hz]; exact hr.ne'
    have hc : Real.cos (Complex.arg ⟨α, β⟩) = α / r := by rw [Complex.cos_arg hz0, hz]
    have hs : Real.sin (Complex.arg ⟨α, β⟩) = β / r := by rw [Complex.sin_arg, hz]
    have e : α * (α / r) + β * (β / r) = r := by field_simp; linarith
    have h1 := (h (Complex.arg ⟨α, β⟩)).2
    have h2 := (h (Complex.arg ⟨α, β⟩ + Real.pi)).1
    rw [Real.cos_add_pi, Real.sin_add_pi] at h2
    rw [hc, hs] at h1 h2
    have h3 := h 0
    simp only [Real.cos_zero, Real.sin_zero, mul_zero, add_zero, mul_one] at h3
    have h4 : c₀ + r ≤ M := by linarith
    have h5 : r ≤ c₀ := by linarith
    have h6 : α ≤ r := by nlinarith [sq_nonneg β]
    have h7 : 0 ≤ r + α := by nlinarith [sq_nonneg β]
    nlinarith [mul_nonneg (sub_nonneg.2 h6) h7, mul_nonneg h3.1 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)]

/-- The commutator of `A` with the diagonal matrix of `δ`, as a bilinear form. -/
def comm (A : Matrix (Fin n) (Fin n) ℝ) (δ : Fin n → ℤ) (x y : Fin n → ℝ) : ℝ :=
  ∑ j, ∑ l, A j l * (δ l - δ j) * (x j * y l)

lemma comm_sq_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (δ : Fin n → ℤ)
    (hδ : ∀ j l, A j l ≠ 0 → |δ j - δ l| ≤ 1) (x y : Fin n → ℝ) :
    4 * comm A δ x y ^ 2 ≤ (x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y) * (specNorm A * (sq x + sq y)) := by
  have hsym : ∀ j l, A j l = A l j := fun j l => by simpa using (hA.1.apply j l).symm
  let P : ℝ → Fin n → ℝ := fun θ j => Real.cos (θ * δ j) * x j - Real.sin (θ * δ j) * y j
  let Q : ℝ → Fin n → ℝ := fun θ j => Real.sin (θ * δ j) * x j + Real.cos (θ * δ j) * y j
  have form : ∀ v : Fin n → ℝ, v ⬝ᵥ A *ᵥ v = ∑ j, ∑ l, A j l * (v j * v l) := fun v => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let c₀ := ∑ j, ∑ l, if δ j = δ l then A j l * (x j * x l + y j * y l) else 0
  let α := ∑ j, ∑ l, if δ j = δ l then 0 else A j l * (x j * x l + y j * y l)
  let β := ∑ j, ∑ l, A j l * (δ j - δ l) * (x j * y l - y j * x l)
  have hf : ∀ θ, P θ ⬝ᵥ A *ᵥ P θ + Q θ ⬝ᵥ A *ᵥ Q θ = c₀ + α * Real.cos θ + β * Real.sin θ := by
    intro θ
    rw [form, form]
    simp only [c₀, α, β, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have h1 : P θ j * P θ l + Q θ j * Q θ l = Real.cos (θ * δ j - θ * δ l) * (x j * x l + y j * y l) +
        Real.sin (θ * δ j - θ * δ l) * (x j * y l - y j * x l) := by
      simp only [P, Q, Real.cos_sub, Real.sin_sub]; ring
    rw [← mul_add, h1]
    by_cases h0 : A j l = 0
    · simp [h0]
    · have h2 := abs_le.1 (hδ j l h0)
      have h3 : δ j - δ l = 0 ∨ δ j - δ l = 1 ∨ δ j - δ l = -1 := by omega
      rw [← mul_sub, ← Int.cast_sub]
      rcases h3 with h | h | h
      · rw [if_pos (by omega), if_pos (by omega), h]; simp
      · rw [if_neg (by omega), if_neg (by omega), h]; simp; ring
      · rw [if_neg (by omega), if_neg (by omega), h]; simp; ring
  have hn : ∀ θ, sq (P θ) + sq (Q θ) = sq x + sq y := by
    intro θ
    simp only [sq, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Real.sin_sq_add_cos_sq (θ * δ j)
    simp only [P, Q]
    linear_combination (x j * x j + y j * y j) * this
  have q : ∀ v, 0 ≤ v ⬝ᵥ A *ᵥ v := fun v => by simpa using hA.dotProduct_mulVec_nonneg v
  have h := slope (c₀ := c₀) (α := α) (β := β) (M := specNorm A * (sq x + sq y)) fun θ => by
    rw [← hf]
    refine ⟨add_nonneg (q _) (q _), ?_⟩
    rw [← hn θ, mul_add]
    exact add_le_add (form_le A _) (form_le A _)
  have h0 := hf 0
  have hP0 : P 0 = x := by ext j; simp [P]
  have hQ0 : Q 0 = y := by ext j; simp [Q]
  rw [hP0, hQ0, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at h0
  rw [← h0] at h
  have hβ : β = -(2 * comm A δ x y) := by
    have e1 : β = ∑ j, ∑ l, A j l * (δ j - δ l) * (x j * y l) - ∑ j, ∑ l, A j l * (δ j - δ l) * (y j * x l) := by
      simp only [β, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ j, ∑ l, A j l * (δ j - δ l) * (x j * y l) = -comm A δ x y := by
      simp only [comm, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e3 : ∑ j, ∑ l, A j l * (δ j - δ l) * (y j * x l) = comm A δ x y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [hsym l j]; ring
    rw [e1, e2, e3]; ring
  rw [hβ] at h
  linarith

/-- The weighted length of a column of the inverse. -/
lemma weighted {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (i : Fin n) (δ : Fin n → ℤ) (hi : δ i = 0)
    (hδ : ∀ j l, A j l ≠ 0 → |δ j - δ l| ≤ 1) :
    ∑ j, (δ j : ℝ) ^ 2 * A⁻¹ i j ^ 2 ≤ specNorm A * specNorm A⁻¹ ^ 3 := by
  have hdet := (isUnit_iff_isUnit_det A).1 hA.isUnit
  have hs : A⁻¹.IsSymm := by simpa [IsSymm, IsHermitian] using hA.inv.1
  have hμ := specNorm_nonneg A⁻¹
  have ha := specNorm_nonneg A
  set μ := specNorm A⁻¹
  let b : Fin n → ℝ := Pi.single i 1
  have hb : sq b = 1 := by simp [sq, b]
  set g := A⁻¹ *ᵥ b with hg
  have hgj : ∀ j, g j = A⁻¹ i j := fun j => by simp [hg, b, hs.apply i j]
  have hAg : A *ᵥ g = b := by rw [hg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  let z : Fin n → ℝ := fun j => δ j * g j
  have hz : sq z = ∑ j, (δ j : ℝ) ^ 2 * A⁻¹ i j ^ 2 := by
    simp only [sq, dotProduct, z, hgj]; exact Finset.sum_congr rfl fun _ _ => by ring
  set y := A⁻¹ *ᵥ z with hy
  have hAy : A *ᵥ y = z := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hsA : A.IsSymm := by simpa [IsSymm, IsHermitian] using hA.1
  -- the commutator identity
  have hcomm : ∀ t : ℝ, comm A δ (t • y) g = t * sq z := by
    intro t
    have e1 : comm A δ (t • y) g = t * (y ⬝ᵥ A *ᵥ z) - t * ∑ j, y j * δ j * (A *ᵥ g) j := by
      simp only [comm, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib, z, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : ∑ j, y j * δ j * (A *ᵥ g) j = 0 := by
      rw [hAg]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases eq_or_ne j i with h | h
      · rw [h, hi]; simp
      · simp [b, h]
    rw [e1, e2, dot_symm hsA, hAy]; simp [sq]
  rw [← hz]
  rcases (sq_nonneg' z).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have k1 : sq g ≤ μ ^ 2 := by simpa [hb] using sq_mulVec_le A⁻¹ b
  have k2 : g ⬝ᵥ A *ᵥ g ≤ μ := by
    rw [hAg, dotProduct_comm]; simpa [hb] using form_le A⁻¹ b
  have k3 : sq y ≤ μ ^ 2 * sq z := sq_mulVec_le A⁻¹ z
  have k4 : y ⬝ᵥ A *ᵥ y ≤ μ * sq z := by
    rw [hAy, dotProduct_comm]; exact form_le A⁻¹ z
  set S := sq z
  set t := (√S)⁻¹
  have ht : t ^ 2 * S = 1 := by simp only [t]; rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  have h := comm_sq_le hA.posSemidef δ hδ (t • y) g
  have m1 : (t • y) ⬝ᵥ A *ᵥ (t • y) = t ^ 2 * (y ⬝ᵥ A *ᵥ y) := by
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have m2 : sq (t • y) = t ^ 2 * sq y := by
    simp only [sq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [hcomm, m1, m2] at h
  have ht2 := sq_nonneg t
  have n1 : t ^ 2 * (y ⬝ᵥ A *ᵥ y) + g ⬝ᵥ A *ᵥ g ≤ 2 * μ := by
    have := mul_le_mul_of_nonneg_left k4 ht2
    have e : t ^ 2 * (μ * S) = μ := by linear_combination μ * ht
    linarith
  have n2 : t ^ 2 * sq y + sq g ≤ 2 * μ ^ 2 := by
    have := mul_le_mul_of_nonneg_left k3 ht2
    have e : t ^ 2 * (μ ^ 2 * S) = μ ^ 2 := by linear_combination μ ^ 2 * ht
    linarith
  have n3 : 0 ≤ specNorm A * (t ^ 2 * sq y + sq g) :=
    mul_nonneg ha (add_nonneg (mul_nonneg ht2 (sq_nonneg' _)) (sq_nonneg' _))
  have h1 : (t ^ 2 * (y ⬝ᵥ A *ᵥ y) + g ⬝ᵥ A *ᵥ g) * (specNorm A * (t ^ 2 * sq y + sq g)) ≤
      2 * μ * (specNorm A * (2 * μ ^ 2)) :=
    mul_le_mul n1 (mul_le_mul_of_nonneg_left n2 ha) n3 (by positivity)
  have h2 : 4 * (t * S) ^ 2 = 4 * S := by linear_combination 4 * S * ht
  rw [h2] at h
  nlinarith [h.trans h1]

/-- The weight. -/
noncomputable def wt (R : ℝ) (m : ℕ) : ℝ := R ^ 2 / (R ^ 2 + (m : ℝ) ^ 2)

lemma wt_le {R : ℝ} (hR : 0 < R) (m : ℕ) :
    wt R (m + 1) ≤ R * (Real.arctan ((m + 1 : ℕ) / R) - Real.arctan (m / R)) := by
  have hlt : (m : ℝ) / R < ((m + 1 : ℕ) : ℝ) / R := by gcongr; simp
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope Real.arctan hlt Real.continuous_arctan.continuousOn
    Real.differentiable_arctan.differentiableOn
  have hx0 : 0 ≤ x := le_trans (by positivity) hx.1.le
  have hd : ((m + 1 : ℕ) : ℝ) / R - m / R = 1 / R := by push_cast; ring
  rw [hd, Real.deriv_arctan, eq_div_iff (by positivity)] at he
  rw [← he]
  have h1 : 1 + x ^ 2 ≤ 1 + (((m + 1 : ℕ) : ℝ) / R) ^ 2 := by
    have := pow_le_pow_left₀ hx0 hx.2.le 2
    linarith
  have h2 : wt R (m + 1) = 1 / (1 + (((m + 1 : ℕ) : ℝ) / R) ^ 2) := by unfold wt; field_simp
  rw [h2, show R * (1 / (1 + x ^ 2) * (1 / R)) = 1 / (1 + x ^ 2) by field_simp]
  exact one_div_le_one_div_of_le (by positivity) h1

lemma sum_wt_le {R : ℝ} (hR : 1 ≤ R) (M : ℕ) : 1 + ∑ m ∈ range M, wt R (m + 2) ≤ 2 * R := by
  have hR0 : 0 < R := by linarith
  have h1 : ∑ m ∈ range M, wt R (m + 2) ≤ R * (Real.arctan ((M + 1 : ℕ) / R) - Real.arctan ((1 : ℕ) / R)) := by
    have := Finset.sum_range_sub (fun m : ℕ => Real.arctan ((m + 1 : ℕ) / R)) M
    rw [zero_add] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => wt_le hR0 (m + 1)
  have h2 := (Real.arctan_lt_pi_div_two ((M + 1 : ℕ) / R)).le
  have hx : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
  have h3 : 1 / R - Real.arctan (1 / R) ≤ 1 - Real.pi / 4 := by
    rw [← Real.arctan_one]
    have : Monotone fun x => x - Real.arctan x := by
      refine monotone_of_deriv_nonneg (differentiable_id.sub Real.differentiable_arctan) fun x => ?_
      have hd : HasDerivAt (fun x => x - Real.arctan x) (1 - 1 / (1 + x ^ 2)) x := (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      rw [hd.deriv, sub_nonneg, div_le_one (by positivity)]; nlinarith [sq_nonneg x]
    exact this hx
  have h4 := Real.pi_lt_four
  have h5 : R * (1 / R) = 1 := by field_simp
  rw [Nat.cast_one] at h1
  have h6 : R * (Real.arctan ((M + 1 : ℕ) / R) - Real.arctan (1 / R)) ≤ R * (Real.pi / 2 + (1 - Real.pi / 4 - 1 / R)) :=
    mul_le_mul_of_nonneg_left (by linarith) hR0.le
  nlinarith [mul_pos hR0 (sub_pos.2 h4)]

/-- Summation by parts. -/
lemma sum_weights {R k : ℝ} (hR : 1 ≤ R) (d : Fin n → ℕ)
    (hk : ∀ m : ℕ, 1 ≤ m → ((univ.filter fun j => d j ≤ m).card : ℝ) ≤ k * m) (hk0 : 0 ≤ k) :
    ∑ j, wt R (d j) ≤ k * (2 * R) := by
  set M := univ.sup d
  have hM : ∀ j, d j ≤ M := fun j => Finset.le_sup (mem_univ j)
  have hR0 : 0 < R := by linarith
  have anti : ∀ m, 0 ≤ wt R m - wt R (m + 1) := fun m => by
    unfold wt; rw [sub_nonneg]; push_cast; gcongr; linarith
  have tele : ∀ N d₀ : ℕ, d₀ ≤ N → wt R d₀ = wt R (N + 1) + ∑ m ∈ range (N + 1), if d₀ ≤ m then wt R m - wt R (m + 1) else 0 := by
    intro N
    induction N with
    | zero => intro d₀ h; obtain rfl : d₀ = 0 := by omega
              simp
    | succ N ih =>
      intro d₀ h
      rw [Finset.sum_range_succ, if_pos h]
      rcases Nat.lt_or_ge N d₀ with h1 | h1
      · obtain rfl : d₀ = N + 1 := by omega
        rw [Finset.sum_eq_zero fun m hm => if_neg (by simp at hm; omega)]; ring
      · rw [ih d₀ h1]; ring
  have count : ∀ m : ℕ, ((univ.filter fun j => d j ≤ m).card : ℝ) ≤ k * (max m 1 : ℕ) := fun m => by
    refine le_trans ?_ (hk (max m 1) (le_max_right _ _))
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun j _ h => le_trans h (le_max_left _ _))
  have hn : ((n : ℕ) : ℝ) ≤ k * (M + 1 : ℕ) := by
    have := hk (M + 1) (by omega)
    rwa [Finset.filter_true_of_mem fun j _ => (hM j).trans (by omega), Finset.card_univ, Fintype.card_fin] at this
  have closed : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ) * wt R (N + 1) + ∑ m ∈ range (N + 1), ((max m 1 : ℕ) : ℝ) * (wt R m - wt R (m + 1))
      = 1 + ∑ m ∈ range N, wt R (m + 2) := by
    intro N
    induction N with
    | zero => have : wt R 0 = 1 := by unfold wt; field_simp; simp
              simp [this]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun m => wt R (m + 2)) N, max_eq_left (show 1 ≤ N + 1 by omega)]
      push_cast at ih ⊢; linear_combination ih
  calc ∑ j, wt R (d j) = ∑ j, (wt R (M + 1) + ∑ m ∈ range (M + 1), if d j ≤ m then wt R m - wt R (m + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => tele M _ (hM j)
    _ = n * wt R (M + 1) + ∑ m ∈ range (M + 1), ((univ.filter fun j => d j ≤ m).card : ℝ) * (wt R m - wt R (m + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ k * (M + 1 : ℕ) * wt R (M + 1) + ∑ m ∈ range (M + 1), k * (max m 1 : ℕ) * (wt R m - wt R (m + 1)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hn (by unfold wt; positivity)) ?_
        exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (count m) (anti m)
    _ = k * (((M + 1 : ℕ) : ℝ) * wt R (M + 1) + ∑ m ∈ range (M + 1), ((max m 1 : ℕ) : ℝ) * (wt R m - wt R (m + 1))) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by rw [closed]; exact mul_le_mul_of_nonneg_left (sum_wt_le hR M) hk0

/-- **Demko's inequality with the constant 2.** `d i j` is a distance between the indices, for example `|i - j|` for a
tridiagonal matrix: it changes by at most one along every entry of `A` that is not zero, and at most `k m` indices have
distance at most `m` from `i`, for every `m ≥ 1`. -/
theorem demko {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (k : ℝ) (d : Fin n → Fin n → ℕ) (h0 : ∀ i, d i i = 0)
    (h1 : ∀ i j l, A j l ≠ 0 → d i j ≤ d i l + 1)
    (hk : ∀ i, ∀ m : ℕ, 1 ≤ m → ((univ.filter fun j => d i j ≤ m).card : ℝ) ≤ k * m) :
    rowNorm A⁻¹ ≤ 2 * √k * specNorm A ^ (1 / 4 : ℝ) * specNorm A⁻¹ ^ (5 / 4 : ℝ) := by
  have ha := specNorm_nonneg A
  have hμ := specNorm_nonneg A⁻¹
  refine Real.iSup_le (fun i => ?_) (by positivity)
  have hcond := one_le_cond i.pos hA
  have hk0 : 0 ≤ k := by simpa using (Nat.cast_nonneg _).trans (hk i 1 le_rfl)
  have hsym : ∀ j l, A j l = A l j := fun j l => by simpa using (hA.1.apply j l).symm
  have hw := weighted hA i (fun j => (d i j : ℤ)) (by simp [h0]) fun j l h => by
    have a := h1 i j l h
    have b := h1 i l j (by rwa [hsym l j])
    rw [abs_le]; omega
  have hg : ∑ j, A⁻¹ i j ^ 2 ≤ specNorm A⁻¹ ^ 2 := by
    have := sq_mulVec_le A⁻¹ (Pi.single i 1)
    have hs : A⁻¹.IsSymm := by simpa [IsSymm, IsHermitian] using hA.inv.1
    have h1 : sq (Pi.single i 1 : Fin n → ℝ) = 1 := by simp [sq]
    rw [h1, mul_one] at this
    simpa [sq, dotProduct, pow_two, hs.apply i] using this
  set a := specNorm A
  set μ := specNorm A⁻¹
  set R := √(a * μ)
  have hR2 : R ^ 2 = a * μ := Real.sq_sqrt (by positivity)
  have hR : 1 ≤ R := Real.one_le_sqrt.2 hcond
  have hR0 : 0 < R := by linarith
  have hW := sum_weights hR (d i) (hk i) hk0
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => √(wt R (d i j))) (fun j => |A⁻¹ i j| / √(wt R (d i j)))
  have wpos : ∀ m, 0 < wt R m := fun m => by unfold wt; positivity
  have e1 : ∀ j, √(wt R (d i j)) * (|A⁻¹ i j| / √(wt R (d i j))) = |A⁻¹ i j| := fun j => by
    have := Real.sqrt_pos.2 (wpos (d i j)); field_simp
  have e2 : ∀ j, √(wt R (d i j)) ^ 2 = wt R (d i j) := fun j => Real.sq_sqrt (wpos _).le
  have e3 : ∀ j, (|A⁻¹ i j| / √(wt R (d i j))) ^ 2 = A⁻¹ i j ^ 2 + ((d i j : ℤ) : ℝ) ^ 2 * A⁻¹ i j ^ 2 / R ^ 2 := fun j => by
    rw [div_pow, e2, sq_abs]; unfold wt; push_cast; field_simp
  simp only [e1, e2, e3] at cs
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at cs
  have h5 : (∑ j, ((d i j : ℤ) : ℝ) ^ 2 * A⁻¹ i j ^ 2) / R ^ 2 ≤ μ ^ 2 := by
    rw [div_le_iff₀ (by positivity), hR2]; linarith
  have h6 : (∑ j, |A⁻¹ i j|) ^ 2 ≤ k * (2 * R) * (2 * μ ^ 2) :=
    cs.trans (mul_le_mul hW (by linarith) (by positivity) (by positivity))
  refine le_of_sq_le_sq (h6.trans (le_of_eq ?_)) (by positivity)
  have p1 : (a ^ (1 / 4 : ℝ)) ^ 2 * (μ ^ (5 / 4 : ℝ)) ^ 2 = R * μ ^ 2 := by
    have q1 : (a ^ (1 / 4 : ℝ)) ^ 2 = √a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha, Real.sqrt_eq_rpow]; norm_num
    have q2 : (μ ^ (5 / 4 : ℝ)) ^ 2 = √μ * μ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμ, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_add_of_nonneg hμ (by norm_num) (by norm_num)]; norm_num
    rw [q1, q2, ← mul_assoc, ← Real.sqrt_mul ha]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk0]
  linear_combination -4 * k * p1

/-- The case of tridiagonal matrices, with `k = 3`. -/
theorem demko_tridiagonal {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hT : Tridiagonal A) :
    rowNorm A⁻¹ ≤ 2 * √3 * specNorm A ^ (1 / 4 : ℝ) * specNorm A⁻¹ ^ (5 / 4 : ℝ) := by
  refine demko hA 3 (fun i j => (i - j : ℕ) + (j - i : ℕ)) (by simp) (fun i j l h => ?_) (fun i m hm => ?_)
  · have : ¬ ((j : ℕ) + 1 < l ∨ (l : ℕ) + 1 < j) := fun h' => h (hT j l h')
    omega
  · have : (univ.filter fun j : Fin n => (i - j : ℕ) + (j - i : ℕ) ≤ m).card ≤ 3 * m := by
      calc _ ≤ (Finset.Icc ((i : ℕ) - m) (i + m)).card := by
            refine Finset.card_le_card_of_injOn (fun j : Fin n => (j : ℕ)) (fun j hj => ?_) (fun a _ b _ h => Fin.ext h)
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
            simp only [coe_Icc, Set.mem_Icc]; omega
        _ ≤ 3 * m := by rw [Nat.card_Icc]; omega
    exact_mod_cast this

end demko
end InverseBandNorm

#print axioms InverseBandNorm.no_constant
#print axioms InverseBandNorm.exponent
#print axioms InverseBandNorm.exponent_normalized
#print axioms InverseBandNorm.isLUB_tridiagonal
#print axioms InverseBandNorm.isLUB_posDef
#print axioms InverseBandNorm.demko
#print axioms InverseBandNorm.demko_tridiagonal
