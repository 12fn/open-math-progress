import Mathlib

/-!
# Conjecture 8 of Ferrandi, Kravchenko, Hochstenbach and Oliveira (arXiv 2211.08120)

Let `B` be a real symmetric positive semidefinite and `W` a real symmetric positive definite `n × n`
matrix.  The trace ratio method looks, for each `k ≥ 1`, for an `n × k` matrix `V_k` with orthonormal
columns that maximises `tr(Vᵀ B V) / tr(Vᵀ W V)`.  Conjecture 8 says that the numerator
`tr(V_kᵀ B V_k)` does not decrease when `k` grows.  (Compared with version 2 of the
paper.  The uniqueness condition below is not in the conjecture; it follows the description of Google
DeepMind's formal version.)

The first section holds the definitions and the statements (`Conjecture8`, `StrongForm`,
`ChainDown`, `ChainUp`, `UniquenessNeeded`), the end of the file their proofs.

The proof needs no eigenvalues.  Let `r ≤ s` be the optimal ratios in dimensions `k+1` and `k`.  The
space of `V_{k+1}` has a unit vector `w` orthogonal to `V_k`; let `U` be an orthonormal basis of the
rest of that space.  With `M = B - r W`, optimality of `V_{k+1}` against `(V_k, w)` gives
`tr(V_kᵀ M V_k) ≤ tr(Uᵀ M U)`, and optimality of `V_k` against `U` gives
`tr(Uᵀ (B - s W) U) ≤ 0 = tr(V_kᵀ (B - s W) V_k)`.  If `r < s`, both traces of `U` are at least those
of `V_k`; if `r = s`, then `U` is a maximiser in dimension `k` as well.
-/

open Matrix

namespace TraceRatio

variable {n k : ℕ}

/-- The trace ratio `tr(Vᵀ B V) / tr(Vᵀ W V)`. -/
noncomputable def ratio (B W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (Vᵀ * B * V).trace / (Vᵀ * W * V).trace

/-- `V` is an `n × k` matrix with orthonormal columns that maximises the trace ratio among all
`n × k` matrices with orthonormal columns. -/
def IsMaximiser (B W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Vᵀ * V = 1 ∧ ∀ U : Matrix (Fin n) (Fin k) ℝ, Uᵀ * U = 1 → ratio B W U ≤ ratio B W V

/-- The optimal `k`-dimensional subspace is unique: all maximisers have the same column space. -/
def UniqueSubspace (B W : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  ∀ U V : Matrix (Fin n) (Fin k) ℝ, IsMaximiser B W U → IsMaximiser B W V →
    LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin

/-- **Conjecture 8**, with the optimal subspaces in dimensions `k` and `k+1` assumed unique. -/
def Conjecture8 : Prop :=
  ∀ (n k : ℕ) (B W : Matrix (Fin n) (Fin n) ℝ), B.PosSemidef → W.PosDef → 0 < k →
    UniqueSubspace B W k → UniqueSubspace B W (k + 1) →
    ∀ (V : Matrix (Fin n) (Fin k) ℝ) (V' : Matrix (Fin n) (Fin (k + 1)) ℝ),
      IsMaximiser B W V → IsMaximiser B W V' →
      (Vᵀ * B * V).trace ≤ (V'ᵀ * B * V').trace

/-- A stronger form.  Uniqueness is needed in dimension `k` only, and only if the two optimal ratios
are equal.  The denominator grows strictly, and so does the numerator if `B` is positive definite. -/
def StrongForm : Prop :=
  ∀ (n k : ℕ) (B W : Matrix (Fin n) (Fin n) ℝ), B.PosSemidef → W.PosDef → 0 < k →
    ∀ (V : Matrix (Fin n) (Fin k) ℝ) (V' : Matrix (Fin n) (Fin (k + 1)) ℝ),
      IsMaximiser B W V → IsMaximiser B W V' →
      (ratio B W V' = ratio B W V → UniqueSubspace B W k) →
      (Vᵀ * B * V).trace ≤ (V'ᵀ * B * V').trace ∧
      (Vᵀ * W * V).trace < (V'ᵀ * W * V').trace ∧
      (B.PosDef → (Vᵀ * B * V).trace < (V'ᵀ * B * V').trace)

/-- No uniqueness at all: below every maximiser for `k+1` there is a suitable one for `k`. -/
def ChainDown : Prop :=
  ∀ (n k : ℕ) (B W : Matrix (Fin n) (Fin n) ℝ), B.PosSemidef → W.PosDef → 0 < k →
    ∀ V' : Matrix (Fin n) (Fin (k + 1)) ℝ, IsMaximiser B W V' →
      ∃ V : Matrix (Fin n) (Fin k) ℝ, IsMaximiser B W V ∧
        (Vᵀ * B * V).trace ≤ (V'ᵀ * B * V').trace ∧ (Vᵀ * W * V).trace < (V'ᵀ * W * V').trace

/-- No uniqueness at all: above every maximiser for `k < n` there is a suitable one for `k+1`. -/
def ChainUp : Prop :=
  ∀ (n k : ℕ) (B W : Matrix (Fin n) (Fin n) ℝ), B.PosSemidef → W.PosDef → 0 < k → k + 1 ≤ n →
    ∀ V : Matrix (Fin n) (Fin k) ℝ, IsMaximiser B W V →
      ∃ V' : Matrix (Fin n) (Fin (k + 1)) ℝ, IsMaximiser B W V' ∧
        (Vᵀ * B * V).trace ≤ (V'ᵀ * B * V').trace ∧ (Vᵀ * W * V).trace < (V'ᵀ * W * V').trace

/-- For arbitrary maximisers the uniqueness assumption cannot be dropped. -/
def UniquenessNeeded : Prop :=
  ∃ (B W : Matrix (Fin 3) (Fin 3) ℝ) (V : Matrix (Fin 3) (Fin 1) ℝ)
    (V' : Matrix (Fin 3) (Fin 2) ℝ), B.PosDef ∧ W.PosDef ∧ IsMaximiser B W V ∧
    IsMaximiser B W V' ∧ (V'ᵀ * B * V').trace < (Vᵀ * B * V).trace

/-! ## Proofs -/

/-- tr(Vᵀ M V) -/
def tq (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) : ℝ := (Vᵀ * M * V).trace

/-- append a column -/
def app (V : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) : Matrix (Fin n) (Fin (k + 1)) ℝ :=
  Matrix.of fun i => Fin.snoc (V i) (w i)

lemma tq_eq (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    tq M V = ∑ j, V.col j ⬝ᵥ M *ᵥ V.col j := by
  simp only [tq, Matrix.trace, Matrix.diag, Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.mul_apply, dotProduct, mulVec]

lemma app_col_castSucc (V : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) (j : Fin k) :
    (app V w).col j.castSucc = V.col j := by ext i; simp [app]

lemma app_col_last (V : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) :
    (app V w).col (Fin.last k) = w := by ext i; simp [app]

lemma tq_app (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) :
    tq M (app V w) = tq M V + w ⬝ᵥ M *ᵥ w := by
  simp [tq_eq, Fin.sum_univ_castSucc, app_col_castSucc, app_col_last]

lemma orth_iff (V : Matrix (Fin n) (Fin k) ℝ) :
    Vᵀ * V = 1 ↔ ∀ i j, V.col i ⬝ᵥ V.col j = if i = j then 1 else 0 := by
  rw [← Matrix.ext_iff]
  simp [Matrix.mul_apply, dotProduct, Matrix.one_apply]

lemma app_orth (V : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) :
    (app V w)ᵀ * app V w = 1 ↔ Vᵀ * V = 1 ∧ (∀ j, V.col j ⬝ᵥ w = 0) ∧ w ⬝ᵥ w = 1 := by
  rw [orth_iff, orth_iff]
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun j => ?_, ?_⟩
    · simpa [app_col_castSucc] using h i.castSucc j.castSucc
    · simpa [app_col_castSucc, app_col_last, (Fin.castSucc_lt_last j).ne] using
        h j.castSucc (Fin.last k)
    · simpa [app_col_last] using h (Fin.last k) (Fin.last k)
  · rintro ⟨h1, h2, h3⟩ i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [app_col_last, h3]
    · simp [app_col_castSucc, app_col_last, (Fin.castSucc_lt_last j).ne', dotProduct_comm w, h2]
    · simp [app_col_castSucc, app_col_last, (Fin.castSucc_lt_last i).ne, h2]
    · simp [app_col_castSucc, h1]

/-- Every matrix with `k+1` columns has the form `app U w`. -/
lemma eq_app (V : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    V = app (V.submatrix id Fin.castSucc) (V.col (Fin.last k)) := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [app]

/-- Invariance under a change of orthonormal basis. -/
lemma tq_mul_orth (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : Q * Qᵀ = 1) : tq M (V * Q) = tq M V := by
  have : (V * Q)ᵀ * M * (V * Q) = Qᵀ * ((Vᵀ * M * V) * Q) := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [tq, this, Matrix.trace_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_one, tq]

lemma tq_eq_proj (M : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    tq M V = (M * (V * Vᵀ)).trace := by
  rw [tq, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

lemma proj_mul_of_range_le {U V : Matrix (Fin n) (Fin k) ℝ} (hV : Vᵀ * V = 1)
    (h : LinearMap.range U.mulVecLin ≤ LinearMap.range V.mulVecLin) : V * Vᵀ * U = U := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  obtain ⟨x, hx⟩ := h (LinearMap.mem_range_self U.mulVecLin (Pi.single j 1))
  simp only [mulVecLin_apply] at hx
  rw [← mulVec_mulVec, ← hx, mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- Orthonormal matrices with the same column space have the same projector. -/
lemma proj_eq_of_range_eq {U V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (h : LinearMap.range U.mulVecLin = LinearMap.range V.mulVecLin) : U * Uᵀ = V * Vᵀ := by
  have h1 := proj_mul_of_range_le hV h.le
  have h2 := proj_mul_of_range_le hU h.ge
  calc U * Uᵀ = (U * (V * Vᵀ * U)ᵀ) := by rw [h1]
    _ = U * Uᵀ * V * Vᵀ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]
    _ = V * Vᵀ := by rw [h2]

/-- A unit vector of `ℝ^(k+1)` is the last column of an orthogonal matrix. -/
lemma exists_orth_last (a : Fin (k + 1) → ℝ) (ha : a ⬝ᵥ a = 1) :
    ∃ Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, Q * Qᵀ = 1 ∧ Q.col (Fin.last k) = a := by
  let v : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)) := fun _ => WithLp.toLp 2 a
  have hv : Orthonormal ℝ (({Fin.last k} : Set (Fin (k + 1))).domRestrict v) := by
    refine ⟨fun i => ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    have : ‖WithLp.toLp 2 a‖ ^ 2 = (1 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [dotProduct, sq] using ha
    have h0 := norm_nonneg (WithLp.toLp 2 a)
    change ‖WithLp.toLp 2 a‖ = 1
    nlinarith
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Matrix.of fun i j => b j i, ?_, ?_⟩
  · rw [mul_eq_one_comm]
    ext i j
    have := orthonormal_iff_ite.mp b.orthonormal i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · ext i
    simp [Matrix.col, hb (Fin.last k) (by simp), v]

/-- Exchange: given orthonormal `X` (`n × k`) and `V` (`n × (k+1)`), the space of `V` contains a unit
vector `w` orthogonal to `X`, and `V` may be replaced by `app U w` without changing any trace. -/
lemma exchange (X : Matrix (Fin n) (Fin k) ℝ) (V : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (hV : Vᵀ * V = 1) :
    ∃ (U : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ), Uᵀ * U = 1 ∧ w ⬝ᵥ w = 1 ∧
      (∀ j, X.col j ⬝ᵥ w = 0) ∧ ∀ M, tq M V = tq M U + w ⬝ᵥ M *ᵥ w := by
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := (Xᵀ * V).mulVecLin) (by simp)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hpos : 0 < a ⬝ᵥ a := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => ha0 ?_
    exact dotProduct_self_eq_zero.mp h.symm
  obtain ⟨Q, hQ, hQl⟩ := exists_orth_last ((√(a ⬝ᵥ a))⁻¹ • a) (by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := Real.mul_self_sqrt hpos.le
    have h' := Real.sqrt_pos.mpr hpos
    field_simp; nlinarith)
  have ho : (V * Q)ᵀ * (V * Q) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul,
      mul_eq_one_comm, hQ]
  have hw : (V * Q).col (Fin.last k) = V *ᵥ ((√(a ⬝ᵥ a))⁻¹ • a) := by
    rw [← hQl]; ext i; simp [Matrix.mul_apply, mulVec, dotProduct]
  have h1 := eq_app (V * Q)
  have h2 := (app_orth _ _).mp (h1 ▸ ho)
  refine ⟨_, _, h2.1, h2.2.2, fun j => ?_, fun M => ?_⟩
  · have h3 : (Xᵀ * V) *ᵥ a = 0 := LinearMap.mem_ker.mp ha
    rw [hw, mulVec_smul, dotProduct_smul]
    have : X.col j ⬝ᵥ V *ᵥ a = ((Xᵀ * V) *ᵥ a) j := by
      rw [← mulVec_mulVec]; simp [mulVec, dotProduct]
    rw [this, h3]; simp
  · rw [← tq_app, ← h1, tq_mul_orth _ _ _ hQ]

lemma tq_sub_smul (B W : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    tq (B - r • W) V = tq B V - r * tq W V := by
  simp [tq, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

lemma dot_sub_smul (B W : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (w : Fin n → ℝ) :
    w ⬝ᵥ (B - r • W) *ᵥ w = w ⬝ᵥ B *ᵥ w - r * (w ⬝ᵥ W *ᵥ w) := by
  simp [sub_mulVec, smul_mulVec, dotProduct_sub]

lemma tq_nonneg {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef)
    (V : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ tq B V := by
  rw [tq_eq]
  exact Finset.sum_nonneg fun j _ => by simpa using hB.dotProduct_mulVec_nonneg (V.col j)

lemma dot_pos {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) (w : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) :
    0 < w ⬝ᵥ W *ᵥ w := by
  have : w ≠ 0 := by rintro rfl; simp at hw
  simpa using hW.dotProduct_mulVec_pos this

lemma tq_pos {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) (hk : 0 < k)
    (V : Matrix (Fin n) (Fin k) ℝ) (hV : Vᵀ * V = 1) : 0 < tq W V := by
  rw [tq_eq]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Finset.sum_pos (fun j _ => dot_pos hW _ (by simpa using (orth_iff V).mp hV j j))
    Finset.univ_nonempty

lemma ratio_eq (B W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    ratio B W V = tq B V / tq W V := rfl

/-- Some `k` of the `k+1` columns do at least as well (averaging). -/
lemma exists_drop (M : Matrix (Fin n) (Fin n) ℝ) (hk : 0 < k) (V : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (hV : Vᵀ * V = 1) (h0 : 0 ≤ tq M V) :
    ∃ U : Matrix (Fin n) (Fin k) ℝ, Uᵀ * U = 1 ∧ 0 ≤ tq M U := by
  have key : ∑ j, tq M (V.submatrix id (Fin.succAbove j)) = k * tq M V := by
    have : ∀ j : Fin (k + 1), tq M (V.submatrix id (Fin.succAbove j)) =
        tq M V - V.col j ⬝ᵥ M *ᵥ V.col j := fun j => by
      rw [tq_eq, tq_eq, Fin.sum_univ_succAbove _ j]
      simp only [add_sub_cancel_left]
      rfl
    simp only [this, Finset.sum_sub_distrib, ← tq_eq]
    simp; ring
  by_contra hcon
  push Not at hcon
  have hneg : ∑ j, tq M (V.submatrix id (Fin.succAbove j)) < 0 := by
    refine Finset.sum_neg (fun j _ => hcon _ ?_) Finset.univ_nonempty
    rw [orth_iff] at hV ⊢
    intro a b
    have := hV (j.succAbove a) (j.succAbove b)
    simp only [Fin.succAbove_right_inj] at this
    exact this
  rw [key] at hneg
  have : (0 : ℝ) ≤ k * tq M V := by positivity
  linarith

variable {B W : Matrix (Fin n) (Fin n) ℝ}

/-- The optimal ratio does not increase with the dimension. -/
theorem ratio_antitone (hW : W.PosDef) (hk : 0 < k)
    {V : Matrix (Fin n) (Fin k) ℝ} {V' : Matrix (Fin n) (Fin (k + 1)) ℝ}
    (hV : IsMaximiser B W V) (hV' : IsMaximiser B W V') : ratio B W V' ≤ ratio B W V := by
  have hc := tq_pos hW k.succ_pos V' hV'.1
  obtain ⟨U, hU, h0⟩ := exists_drop (B - ratio B W V' • W) hk V' hV'.1 (by
    rw [tq_sub_smul, ratio_eq, div_mul_cancel₀ _ hc.ne', sub_self])
  refine le_trans ?_ (hV.2 U hU)
  rw [tq_sub_smul] at h0
  rw [ratio_eq B W U, le_div_iff₀ (tq_pos hW hk U hU)]
  linarith

/-- The core: for maximisers `V`, `V'` in dimensions `k`, `k+1` there is an orthonormal `U` and a unit
vector `w` that split the traces of `V'`, and either the numerator and denominator of `U` dominate
those of `V`, or the two optimal ratios are equal and `U` is a maximiser too. -/
lemma core (hB : B.PosSemidef) (hW : W.PosDef) (hk : 0 < k)
    {V : Matrix (Fin n) (Fin k) ℝ} {V' : Matrix (Fin n) (Fin (k + 1)) ℝ}
    (hV : IsMaximiser B W V) (hV' : IsMaximiser B W V') :
    ∃ (U : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ), Uᵀ * U = 1 ∧ w ⬝ᵥ w = 1 ∧
      (∀ j, V.col j ⬝ᵥ w = 0) ∧ (∀ M, tq M V' = tq M U + w ⬝ᵥ M *ᵥ w) ∧
      ((ratio B W V' < ratio B W V ∧ tq B V ≤ tq B U ∧ tq W V ≤ tq W U) ∨
        (ratio B W V' = ratio B W V ∧ IsMaximiser B W U ∧
          0 ≤ w ⬝ᵥ (B - ratio B W V • W) *ᵥ w)) := by
  obtain ⟨U, w, hU, hw, hVw, hsplit⟩ := exchange V V' hV'.1
  refine ⟨U, w, hU, hw, hVw, hsplit, ?_⟩
  have hrs := ratio_antitone hW hk hV hV'
  set r := ratio B W V' with hr
  set s := ratio B W V with hs
  have hcV := tq_pos hW hk V hV.1
  have hcU := tq_pos hW hk U hU
  have hcV' := tq_pos hW k.succ_pos V' hV'.1
  -- `r` is nonnegative
  have hr0 : 0 ≤ r := div_nonneg (tq_nonneg hB _) hcV'.le
  -- `V` together with `w` is admissible in dimension `k+1`
  have h1 : tq B V - r * tq W V + w ⬝ᵥ (B - r • W) *ᵥ w ≤ 0 := by
    have ho : (app V w)ᵀ * app V w = 1 := (app_orth V w).mpr ⟨hV.1, hVw, hw⟩
    have := hV'.2 _ ho
    rw [← hr, ratio_eq, div_le_iff₀ (tq_pos hW k.succ_pos _ ho), tq_app, tq_app] at this
    rw [dot_sub_smul]; linarith
  have h2 : tq B U - r * tq W U + w ⬝ᵥ (B - r • W) *ᵥ w = 0 := by
    have : r * tq W V' = tq B V' := by rw [hr, ratio_eq, div_mul_cancel₀ _ hcV'.ne']
    rw [hsplit, hsplit] at this
    rw [dot_sub_smul]; linarith
  have h3 : tq B U ≤ s * tq W U := by
    have := hV.2 U hU
    rwa [← hs, ratio_eq B W U, div_le_iff₀ hcU] at this
  have h4 : s * tq W V = tq B V := by rw [hs, ratio_eq, div_mul_cancel₀ _ hcV.ne']
  rcases hrs.lt_or_eq with hlt | heq
  · left
    have h5 : tq W V ≤ tq W U := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hcon)]
    exact ⟨hlt, by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr h5)], h5⟩
  · right
    rw [heq] at h1 h2
    refine ⟨heq, ⟨hU, fun Y hY => (hV.2 Y hY).trans ?_⟩, by linarith⟩
    rw [← hs, ratio_eq B W U, le_div_iff₀ hcU]
    linarith

/-- Conjecture 8 in the strong form, for given matrices. -/
theorem numerator_le (hB : B.PosSemidef) (hW : W.PosDef) (hk : 0 < k)
    {V : Matrix (Fin n) (Fin k) ℝ} {V' : Matrix (Fin n) (Fin (k + 1)) ℝ}
    (hV : IsMaximiser B W V) (hV' : IsMaximiser B W V')
    (huniq : ratio B W V' = ratio B W V → UniqueSubspace B W k) :
    (Vᵀ * B * V).trace ≤ (V'ᵀ * B * V').trace ∧
    (Vᵀ * W * V).trace < (V'ᵀ * W * V').trace ∧
    (B.PosDef → (Vᵀ * B * V).trace < (V'ᵀ * B * V').trace) := by
  change tq B V ≤ tq B V' ∧ tq W V < tq W V' ∧ (B.PosDef → tq B V < tq B V')
  obtain ⟨U, w, hU, hw, -, hsplit, h⟩ := core hB hW hk hV hV'
  have hUV : tq B V ≤ tq B U ∧ tq W V ≤ tq W U := by
    rcases h with ⟨_, h⟩ | ⟨heq, hmax, _⟩
    · exact h
    · have := proj_eq_of_range_eq hV.1 hmax.1 (huniq heq V U hV hmax)
      constructor <;> rw [tq_eq_proj, tq_eq_proj, this]
  have hBw : 0 ≤ w ⬝ᵥ B *ᵥ w := by simpa using hB.dotProduct_mulVec_nonneg w
  rw [hsplit, hsplit]
  exact ⟨by linarith, by linarith [dot_pos hW w hw], fun hB' => by linarith [dot_pos hB' w hw]⟩

/-- Maximisers exist. -/
theorem exists_isMaximiser (B : Matrix (Fin n) (Fin n) ℝ) (hW : W.PosDef) (hk : 0 < k)
    (hkn : k ≤ n) : ∃ V : Matrix (Fin n) (Fin k) ℝ, IsMaximiser B W V := by
  let S : Set (Matrix (Fin n) (Fin k) ℝ) := {V | Vᵀ * V = 1}
  have hcl : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have hbd : S ⊆ Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1 := by
    intro V hV i _ j _
    have h := (orth_iff V).mp hV j j
    simp only [if_true, dotProduct, Matrix.col_apply] at h
    have h2 := Finset.single_le_sum (f := fun i => V i j * V i j)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [h] at h2
    exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr h2)
  have hcomp : IsCompact S := IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc) hcl hbd
  have hne : S.Nonempty := by
    refine ⟨(1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hkn), ?_⟩
    change _ = _
    rw [orth_iff]
    intro i j
    simp [dotProduct, Matrix.one_apply, (Fin.castLE_injective hkn).eq_iff, eq_comm (a := i)]
  have hcont : ContinuousOn (ratio B W : Matrix (Fin n) (Fin k) ℝ → ℝ) S := by
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun V hV => (tq_pos hW hk V hV).ne'
  obtain ⟨V, hV, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨V, hV, fun U hU => hmax hU⟩

/-- Without any uniqueness assumption, downwards. -/
theorem exists_smaller (hB : B.PosSemidef) (hW : W.PosDef) (hk : 0 < k)
    {V' : Matrix (Fin n) (Fin (k + 1)) ℝ} (hV' : IsMaximiser B W V') :
    ∃ V : Matrix (Fin n) (Fin k) ℝ, IsMaximiser B W V ∧
      (Vᵀ * B * V).trace ≤ (V'ᵀ * B * V').trace ∧ (Vᵀ * W * V).trace < (V'ᵀ * W * V').trace := by
  have hkn : k + 1 ≤ n := by
    by_contra hcon
    have h := (V'.mulVecLin).ker_ne_bot_of_finrank_lt (by simpa using hcon)
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine ha0 ?_
    have : V' *ᵥ a = 0 := LinearMap.mem_ker.mp ha
    rw [← Matrix.one_mulVec a, ← hV'.1, ← mulVec_mulVec, this, mulVec_zero]
  obtain ⟨V, hV⟩ := exists_isMaximiser B hW hk (by lia)
  obtain ⟨U, w, hU, hw, -, hsplit, h⟩ := core hB hW hk hV hV'
  have hBw : 0 ≤ w ⬝ᵥ B *ᵥ w := by simpa using hB.dotProduct_mulVec_nonneg w
  have hWw := dot_pos hW w hw
  have hb := hsplit B
  have hc := hsplit W
  rcases h with ⟨_, h1, h2⟩ | ⟨_, hmax, _⟩
  · refine ⟨V, hV, ?_⟩
    change tq B V ≤ tq B V' ∧ tq W V < tq W V'
    constructor <;> linarith
  · refine ⟨U, hmax, ?_⟩
    change tq B U ≤ tq B V' ∧ tq W U < tq W V'
    constructor <;> linarith

/-- Without any uniqueness assumption, upwards. -/
theorem exists_larger (hB : B.PosSemidef) (hW : W.PosDef) (hk : 0 < k) (hkn : k + 1 ≤ n)
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : IsMaximiser B W V) :
    ∃ V' : Matrix (Fin n) (Fin (k + 1)) ℝ, IsMaximiser B W V' ∧
      (Vᵀ * B * V).trace ≤ (V'ᵀ * B * V').trace ∧ (Vᵀ * W * V).trace < (V'ᵀ * W * V').trace := by
  obtain ⟨V', hV'⟩ := exists_isMaximiser B hW k.succ_pos hkn
  obtain ⟨U, w, hU, hw, hVw, hsplit, h⟩ := core hB hW hk hV hV'
  have hBw : 0 ≤ w ⬝ᵥ B *ᵥ w := by simpa using hB.dotProduct_mulVec_nonneg w
  have hWw := dot_pos hW w hw
  rcases h with ⟨_, h1, h2⟩ | ⟨heq, _, h0⟩
  · refine ⟨V', hV', ?_⟩
    change tq B V ≤ tq B V' ∧ tq W V < tq W V'
    rw [hsplit, hsplit]
    constructor <;> linarith
  · have ho : (app V w)ᵀ * app V w = 1 := (app_orth V w).mpr ⟨hV.1, hVw, hw⟩
    have hcV := tq_pos hW hk V hV.1
    refine ⟨app V w, ⟨ho, fun Y hY => (hV'.2 Y hY).trans ?_⟩, ?_⟩
    · rw [heq, ratio_eq B W (app V w), le_div_iff₀ (tq_pos hW k.succ_pos _ ho), tq_app, tq_app]
      rw [dot_sub_smul] at h0
      have h4 : ratio B W V * tq W V = tq B V := by rw [ratio_eq, div_mul_cancel₀ _ hcV.ne']
      linarith
    · change tq B V ≤ tq B (app V w) ∧ tq W V < tq W (app V w)
      rw [tq_app, tq_app]
      constructor <;> linarith

/-- Some condition is needed: without uniqueness two maximisers can be in the wrong order. -/
theorem uniquenessNeeded : UniquenessNeeded := by
  have hW : (diagonal ![10, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosDef :=
    PosDef.diagonal fun i => by fin_cases i <;> simp
  have hr : ∀ {k : ℕ} (_ : 0 < k) (V : Matrix (Fin 3) (Fin k) ℝ), Vᵀ * V = 1 →
      ratio ((2 : ℝ) • diagonal ![10, 1, 1]) (diagonal ![10, 1, 1]) V = 2 := by
    intro k hk V hV
    have h := tq_pos hW hk V hV
    rw [ratio, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact mul_div_cancel_right₀ _ h.ne'
  have h1 : (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ)ᵀ *
      (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) ℝ) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : (!![0, 0; 1, 0; 0, 1] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ *
      (!![0, 0; 1, 0; 0, 1] : Matrix (Fin 3) (Fin 2) ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨(2 : ℝ) • diagonal ![10, 1, 1], diagonal ![10, 1, 1], !![1; 0; 0],
    !![0, 0; 1, 0; 0, 1], hW.smul (by norm_num), hW,
    ⟨h1, fun U hU => by rw [hr one_pos U hU, hr one_pos _ h1]⟩,
    ⟨h2, fun U hU => by rw [hr two_pos U hU, hr two_pos _ h2]⟩, ?_⟩
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, diagonal]
  norm_num

theorem strongForm : StrongForm := fun _ _ _ _ hB hW hk _ _ hV hV' h =>
  numerator_le hB hW hk hV hV' h

/-- **Conjecture 8 holds.** -/
theorem conjecture8 : Conjecture8 := fun _ _ _ _ hB hW hk h1 _ _ _ hV hV' =>
  (numerator_le hB hW hk hV hV' fun _ => h1).1

theorem chainDown : ChainDown := fun _ _ _ _ hB hW hk _ hV' => exists_smaller hB hW hk hV'

theorem chainUp : ChainUp := fun _ _ _ _ hB hW hk hkn _ hV => exists_larger hB hW hk hkn hV

end TraceRatio

#print axioms TraceRatio.conjecture8
#print axioms TraceRatio.strongForm
#print axioms TraceRatio.chainDown
#print axioms TraceRatio.chainUp
#print axioms TraceRatio.exists_isMaximiser
#print axioms TraceRatio.ratio_antitone
#print axioms TraceRatio.uniquenessNeeded
