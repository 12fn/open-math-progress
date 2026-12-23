import Mathlib

/-!
# Extra leaks do not change the input-output data (Theorem A, positive part)

Lean version of Theorem A, Part 2, of `../proof.md`.  See `faithfulness.md` for the comparison
with the paper and for what is left out.
-/

open Matrix Polynomial Relation

namespace ExtraLeaks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Definitions (compare these with the paper) -/

section Definitions

/-- The compartmental matrix.  `E j i` means that there is an edge `j → i`; `a i j` is the rate of
that edge (values of `a` at non-edges are ignored); `l j` is the leak of compartment `j`.
Off the diagonal the entry is `a i j` on edges and `0` elsewhere; on the diagonal it is
`-(l j) - ∑ i, a i j`, the sum being over the edges `j → i`. -/
def compMatrix (E : V → V → Prop) [DecidableRel E] (a : V → V → ℝ) (l : V → ℝ) : Matrix V V ℝ :=
  fun i j =>
    if i = j then -(l j) - ∑ k, (if E j k then a k j else 0)
    else if E j i then a i j else 0

/-- Parameter choices `(a, l)` of the model with leak set `L`: every edge rate is positive,
leaks are positive on `L` and zero off `L`.  The full model is `L = Set.univ`. -/
def Params (E : V → V → Prop) (L : Set V) : Set ((V → V → ℝ) × (V → ℝ)) :=
  {p | (∀ i j, E j i → 0 < p.1 i j) ∧ (∀ j ∈ L, 0 < p.2 j) ∧ (∀ j, j ∉ L → p.2 j = 0)}

/-- The `(i, j)` coefficient polynomial of `M`: the cofactor of `X • 1 - M` at row `i`, column `j`,
written as an adjugate entry (note the transposed indices).  `coeffPoly_eq_minor` below shows that
it is `±` the determinant of `X • 1 - M` with row `i` and column `j` removed. -/
noncomputable def coeffPoly {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (i j : n) : ℝ[X] :=
  (charmatrix M).adjugate j i

/-- The determinant of `X • 1 - M` with row `i` and column `j` literally removed.  Removing a row
and a different column only makes sense after listing the indices; `e` is such a listing. -/
noncomputable def minorPoly {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ} (e : n ≃ Fin (m + 1))
    (M : Matrix n n ℝ) (i j : n) : ℝ[X] :=
  ((charmatrix M).submatrix (fun x : Fin m => e.symm ((e i).succAbove x))
    (fun x : Fin m => e.symm ((e j).succAbove x))).det

/-- Input-output data on the whole graph: the characteristic polynomial of the compartmental
matrix and the coefficient polynomials for `i ∈ In`, `j ∈ Out`. -/
noncomputable def ioData (E : V → V → Prop) [DecidableRel E] (In Out : Set V)
    (p : (V → V → ℝ) × (V → ℝ)) : ℝ[X] × (In → Out → ℝ[X]) :=
  ((compMatrix E p.1 p.2).charpoly, fun i j => coeffPoly (compMatrix E p.1 p.2) i j)

/-- The same data with literal minors, for a listing `e` of the vertices. -/
noncomputable def ioDataMinor {m : ℕ} (e : V ≃ Fin (m + 1)) (E : V → V → Prop) [DecidableRel E]
    (In Out : Set V) (p : (V → V → ℝ) × (V → ℝ)) : ℝ[X] × (In → Out → ℝ[X]) :=
  ((compMatrix E p.1 p.2).charpoly, fun i j => minorPoly e (compMatrix E p.1 p.2) i j)

/-- `H_j`: the vertices with a directed path to `j` (including `j`). -/
def reaches (E : V → V → Prop) (j : V) : Set V := {v | ReflTransGen E v j}

noncomputable instance (E : V → V → Prop) (j : V) : Fintype (reaches E j) := Fintype.ofFinite _

/-- The compartmental matrix restricted to `H_j`. -/
def compMatrixOn (E : V → V → Prop) [DecidableRel E] (p : (V → V → ℝ) × (V → ℝ)) (j : V) :
    Matrix (reaches E j) (reaches E j) ℝ :=
  (compMatrix E p.1 p.2).submatrix Subtype.val Subtype.val

/-- Input-output data of the general model.  For each output `j`: the characteristic polynomial of
the matrix on `H_j`, and the `(i, j)` coefficient polynomial on `H_j` for each input `i ∈ H_j`. -/
noncomputable def ioDataGen (E : V → V → Prop) [DecidableRel E] (In Out : Set V)
    (p : (V → V → ℝ) × (V → ℝ)) :
    (j : Out) → ℝ[X] × ({i : reaches E j.1 // i.1 ∈ In} → ℝ[X]) :=
  fun j => ((compMatrixOn E p j.1).charpoly,
    fun i => coeffPoly (compMatrixOn E p j.1) i.1 ⟨j.1, ReflTransGen.refl⟩)

/-- The general data with literal minors, for listings `e j` of the sets `H_j`. -/
noncomputable def ioDataGenMinor (E : V → V → Prop) [DecidableRel E] (In Out : Set V)
    {m : V → ℕ} (e : ∀ j, reaches E j ≃ Fin (m j + 1)) (p : (V → V → ℝ) × (V → ℝ)) :
    (j : Out) → ℝ[X] × ({i : reaches E j.1 // i.1 ∈ In} → ℝ[X]) :=
  fun j => ((compMatrixOn E p j.1).charpoly,
    fun i => minorPoly (e j.1) (compMatrixOn E p j.1) i.1 ⟨j.1, ReflTransGen.refl⟩)

end Definitions

/-! ## Coefficient polynomials and minors -/

section Algebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The adjugate entry is the minor up to the sign `(-1) ^ (e i + e j)`. -/
theorem coeffPoly_eq_minor {m : ℕ} (e : n ≃ Fin (m + 1)) (M : Matrix n n ℝ) (i j : n) :
    coeffPoly M i j = (-1) ^ ((e i : ℕ) + (e j : ℕ)) * minorPoly e M i j := by
  have h := adjugate_submatrix_equiv_self e.symm (charmatrix M)
  have h2 := congrFun (congrFun h (e j)) (e i)
  rw [adjugate_fin_succ_eq_det_submatrix] at h2
  simp only [submatrix_apply, Equiv.symm_apply_apply] at h2
  rw [coeffPoly, ← h2]
  rfl

theorem minorPoly_eq_coeff {m : ℕ} (e : n ≃ Fin (m + 1)) (M : Matrix n n ℝ) (i j : n) :
    minorPoly e M i j = (-1) ^ ((e i : ℕ) + (e j : ℕ)) * coeffPoly M i j := by
  rw [coeffPoly_eq_minor e, ← mul_assoc, ← mul_pow]
  simp

theorem det_conj {R : Type*} [CommRing R] (u v : n → R) (h : ∀ x, u x * v x = 1)
    (N N' : Matrix n n R) (hN : ∀ x y, N' x y = u x * N x y * v y) : N'.det = N.det := by
  have : N' = diagonal u * N * diagonal v := by
    ext x y
    rw [mul_diagonal, diagonal_mul, hN]
  rw [this, det_mul, det_mul, det_diagonal, det_diagonal, mul_right_comm,
    ← Finset.prod_mul_distrib]
  simp [h]

theorem charmatrix_conj (d : n → ℝ) (hd : ∀ x, 0 < d x) (M M' : Matrix n n ℝ)
    (hM : ∀ x y, M' x y = d x * M x y * (d y)⁻¹) (x y : n) :
    charmatrix M' x y = C (d x) * charmatrix M x y * C ((d y)⁻¹) := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : (C (d x) : ℝ[X]) * C ((d x)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (hd x).ne', C_1]
    rw [charmatrix_apply_eq, charmatrix_apply_eq, hM, C_mul, C_mul]
    linear_combination (-X : ℝ[X]) * h1
  · rw [charmatrix_apply_ne _ _ _ hxy, charmatrix_apply_ne _ _ _ hxy, hM, C_mul, C_mul]
    ring

theorem charpoly_conj (d : n → ℝ) (hd : ∀ x, 0 < d x) (M M' : Matrix n n ℝ)
    (hM : ∀ x y, M' x y = d x * M x y * (d y)⁻¹) : M'.charpoly = M.charpoly := by
  refine det_conj (fun x => C (d x)) (fun x => C ((d x)⁻¹)) (fun x => ?_) _ _
    (charmatrix_conj d hd M M' hM)
  rw [← C_mul, mul_inv_cancel₀ (hd x).ne', C_1]

theorem coeffPoly_conj (d : n → ℝ) (hd : ∀ x, 0 < d x) (M M' : Matrix n n ℝ)
    (hM : ∀ x y, M' x y = d x * M x y * (d y)⁻¹) (i j : n) (hi : d i = 1) (hj : d j = 1) :
    coeffPoly M' i j = coeffPoly M i j := by
  rw [coeffPoly, coeffPoly, adjugate_apply, adjugate_apply]
  refine det_conj (fun x => C (d x)) (fun x => C ((d x)⁻¹)) (fun x => ?_) _ _ (fun x y => ?_)
  · rw [← C_mul, mul_inv_cancel₀ (hd x).ne', C_1]
  · by_cases hx : x = i
    · subst hx
      by_cases hy : y = j
      · subst hy; simp [hi, hj]
      · simp [hy]
    · simp only [updateRow_ne hx]
      exact charmatrix_conj d hd M M' hM x y

end Algebra

/-! ## The maximum principle and the row vector `d` -/

section MaxPrinciple

variable (E : V → V → Prop) [DecidableRel E]

/-- `(d A)_j = ∑ i, a i j (d i - d j) - l j d j`. -/
theorem vec_comp (hE : ∀ v, ¬ E v v) (a : V → V → ℝ) (l d : V → ℝ) (j : V) :
    ∑ i, d i * compMatrix E a l i j
      = ∑ i, (if E j i then a i j else 0) * (d i - d j) - l j * d j := by
  have h : ∀ i, d i * compMatrix E a l i j = (if E j i then a i j else 0) * d i
      + (if i = j then d i * (-(l j) - ∑ k, (if E j k then a k j else 0)) else 0) := by
    intro i
    unfold compMatrix
    by_cases hij : i = j
    · subst hij; simp [hE]
    · simp [hij, mul_comm]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

variable {E}

/-- Strict maximum principle: if every vertex can leave `R`, `d > 0` off `R` and `d A ≤ 0` on `R`,
then `d > 0`. -/
theorem pos_of_super (hE : ∀ v, ¬ E v v) {a : V → V → ℝ} {l : V → ℝ}
    (ha : ∀ i j, E j i → 0 < a i j) (hl : ∀ j, 0 ≤ l j) {R : Set V}
    (hR : ∀ r, ∃ k, k ∉ R ∧ ReflTransGen E r k) {d : V → ℝ} (hd : ∀ k, k ∉ R → 0 < d k)
    (hs : ∀ r ∈ R, ∑ i, d i * compMatrix E a l i r ≤ 0) (v : V) : 0 < d v := by
  by_contra hv
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ d ⟨v, Finset.mem_univ v⟩
  have hm0 : d m ≤ 0 := (hm v (Finset.mem_univ v)).trans (not_lt.mp hv)
  obtain ⟨k, hk, hp⟩ := hR m
  have key : d k = d m := by
    clear hk
    induction hp with
    | refl => rfl
    | @tail b c _ hbc ih =>
      have hbR : b ∈ R := by
        by_contra hb
        have := hd b hb
        linarith
      have h1 := hs b hbR
      rw [vec_comp E hE] at h1
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if E b i then a i b else 0) * (d i - d b) := by
        intro i _
        refine mul_nonneg ?_ (by rw [ih]; linarith [hm i (Finset.mem_univ i)])
        split_ifs with h
        · exact (ha i b h).le
        · exact le_rfl
      have h2 := Finset.single_le_sum hnn (Finset.mem_univ c)
      have h3 : l b * d b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hl b) (by rw [ih]; exact hm0)
      simp only [hbc, if_true] at h2
      have h4 : a c b * (d c - d b) ≤ 0 := by linarith
      have h5 : d c - d b ≤ 0 := by
        by_contra h
        exact absurd h4 (not_le.mpr (mul_pos (ha c b hbc) (not_le.mp h)))
      linarith [hm c (Finset.mem_univ c)]
  linarith [hd k hk]

/-- Weak maximum principle. -/
theorem nonneg_of_super (hE : ∀ v, ¬ E v v) {a : V → V → ℝ} {l : V → ℝ}
    (ha : ∀ i j, E j i → 0 < a i j) (hl : ∀ j, 0 ≤ l j) {R : Set V}
    (hR : ∀ r, ∃ k, k ∉ R ∧ ReflTransGen E r k) {d : V → ℝ} (hd : ∀ k, k ∉ R → 0 ≤ d k)
    (hs : ∀ r ∈ R, ∑ i, d i * compMatrix E a l i r ≤ 0) (v : V) : 0 ≤ d v := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  refine (pos_of_super hE ha hl hR (d := fun x => d x + δ)
    (fun k hk => by linarith [hd k hk]) (fun r hr => ?_) v).le
  have h1 := hs r hr
  rw [vec_comp E hE] at h1 ⊢
  simp only [add_sub_add_right_eq_sub]
  nlinarith [mul_nonneg (hl r) hδ.le]

/-- Existence of the row vector: values `f` prescribed off `R`, values `f` of `d A` on `R`. -/
theorem exists_vec (hE : ∀ v, ¬ E v v) {a : V → V → ℝ} {l : V → ℝ}
    (ha : ∀ i j, E j i → 0 < a i j) (hl : ∀ j, 0 ≤ l j) {R : Set V}
    (hR : ∀ r, ∃ k, k ∉ R ∧ ReflTransGen E r k) (f : V → ℝ) :
    ∃ d : V → ℝ, (∀ k, k ∉ R → d k = f k) ∧
      ∀ r ∈ R, ∑ i, d i * compMatrix E a l i r = f r := by
  classical
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun d j => if j ∈ R then ∑ i, d i * compMatrix E a l i j else d j
      map_add' := by
        intro x y; ext j
        by_cases hj : j ∈ R <;> simp [hj, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x; ext j
        by_cases hj : j ∈ R <;> simp [hj, Finset.mul_sum, mul_assoc] }
  have hT : ∀ d j, T d j = if j ∈ R then ∑ i, d i * compMatrix E a l i j else d j :=
    fun _ _ => rfl
  have hker : ∀ d, T d = 0 → ∀ v, 0 ≤ d v := by
    intro d hd
    refine nonneg_of_super hE ha hl hR (fun k hk => ?_) (fun r hr => ?_)
    · have := congrFun hd k
      rw [hT, if_neg hk] at this
      exact this.ge
    · have := congrFun hd r
      rw [hT, if_pos hr] at this
      exact this.le
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    ext v
    have h1 := hker d hd v
    have h2 := hker (-d) (by rw [map_neg, hd, neg_zero]) v
    simp only [Pi.neg_apply] at h2
    exact le_antisymm (neg_nonneg.mp h2) h1
  obtain ⟨d, hd⟩ := (LinearMap.injective_iff_surjective.mp hinj) f
  refine ⟨d, fun k hk => ?_, fun r hr => ?_⟩
  · rw [← hd, hT, if_neg hk]
  · rw [← hd, hT, if_pos hr]

/-- Rescaling: with rates `d i a i j / d j` and leak `-(d A)_j / d_j`, column `j` of the new
matrix is column `j` of `D A D⁻¹`. -/
theorem comp_rescale (hE : ∀ v, ¬ E v v) (a : V → V → ℝ) (l l' d : V → ℝ) (hd : ∀ v, 0 < d v)
    (j : V) (hj : l' j * d j = -∑ i, d i * compMatrix E a l i j) (i : V) :
    compMatrix E (fun x y => d x * a x y * (d y)⁻¹) l' i j
      = d i * compMatrix E a l i j * (d j)⁻¹ := by
  have hdj := (hd j).ne'
  by_cases hij : i = j
  · subst hij
    rw [vec_comp E hE] at hj
    have h1 : ∑ k, (if E i k then d k * a k i * (d i)⁻¹ else 0)
        = (∑ k, (if E i k then a k i else 0) * d k) * (d i)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hj
    simp only [compMatrix, if_true, h1]
    field_simp
    linarith
  · simp only [compMatrix, if_neg hij]
    split_ifs <;> ring

end MaxPrinciple

/-! ## The two rescalings -/

section Core

variable {E : V → V → Prop} [DecidableRel E]

/-- The vertices off `L` that reach `L`. -/
def transient (E : V → V → Prop) (L : Set V) : Set V :=
  {r | r ∉ L ∧ ∃ k ∈ L, ReflTransGen E r k}

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
theorem transient_exit (L : Set V) (r : V) :
    ∃ k, k ∉ transient E L ∧ ReflTransGen E r k := by
  by_cases h : r ∈ transient E L
  · obtain ⟨-, k, hk, hp⟩ := h
    exact ⟨k, fun h' => h'.1 hk, hp⟩
  · exact ⟨r, h, .refl⟩

/-- From the full to the reduced model. -/
theorem full_to_reduced (hE : ∀ v, ¬ E v v) (L : Set V) {p : (V → V → ℝ) × (V → ℝ)}
    (hp : p ∈ Params E Set.univ) :
    ∃ q ∈ Params E L, ∃ d : V → ℝ, (∀ v, 0 < d v) ∧ (∀ v ∈ L, d v = 1) ∧
      ∀ i j, (∃ k ∈ L, ReflTransGen E j k) →
        compMatrix E q.1 q.2 i j = d i * compMatrix E p.1 p.2 i j * (d j)⁻¹ := by
  classical
  obtain ⟨a, l⟩ := p
  obtain ⟨ha, hl, -⟩ := hp
  simp only [Set.mem_univ, true_implies] at ha hl
  have hl0 : ∀ j, 0 ≤ l j := fun j => (hl j).le
  have hR := transient_exit (E := E) L
  obtain ⟨d, hd1, hd2⟩ := exists_vec hE ha hl0 hR (fun v => if v ∈ transient E L then 0 else 1)
  have hd1' : ∀ k, k ∉ transient E L → d k = 1 := fun k hk => by rw [hd1 k hk, if_neg hk]
  have hd2' : ∀ r ∈ transient E L, ∑ i, d i * compMatrix E a l i r = 0 :=
    fun r hr => by rw [hd2 r hr, if_pos hr]
  have hdpos : ∀ v, 0 < d v :=
    pos_of_super hE ha hl0 hR (fun k hk => by rw [hd1' k hk]; exact one_pos)
      (fun r hr => (hd2' r hr).le)
  have hdle : ∀ v, d v ≤ 1 := by
    intro v
    have := nonneg_of_super hE ha hl0 hR (d := fun v => 1 - d v)
      (fun k hk => by rw [hd1' k hk, sub_self]) (fun r hr => ?_) v
    · linarith
    · have h := hd2' r hr
      have h1 := vec_comp E hE a l (fun _ => 1) r
      simp only [sub_self, mul_zero, Finset.sum_const_zero, mul_one, one_mul, zero_sub] at h1
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h, h1]
      linarith [hl r]
  have hLR : ∀ v ∈ L, v ∉ transient E L := fun v hv h => h.1 hv
  refine ⟨(fun x y => d x * a x y * (d y)⁻¹,
      fun j => if j ∈ L then -∑ i, d i * compMatrix E a l i j else 0),
    ⟨fun i j hij => ?_, fun j hj => ?_, fun j hj => ?_⟩, d, hdpos,
    fun v hv => hd1' v (hLR v hv), fun i j hj => ?_⟩
  · exact mul_pos (mul_pos (hdpos i) (ha i j hij)) (inv_pos.mpr (hdpos j))
  · simp only [if_pos hj]
    rw [vec_comp E hE, hd1' j (hLR j hj)]
    have : ∑ i, (if E j i then a i j else 0) * (d i - 1) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith [hdle i])
      split_ifs with h
      · exact (ha i j h).le
      · exact le_rfl
    linarith [hl j]
  · simp only [if_neg hj]
  · refine comp_rescale hE a l _ d hdpos j ?_ i
    by_cases hjL : j ∈ L
    · simp only [if_pos hjL, hd1' j (hLR j hjL), mul_one]
    · simp only [if_neg hjL, hd2' j ⟨hjL, hj⟩, zero_mul, neg_zero]

/-- From the reduced to the full model. -/
theorem reduced_to_full (hE : ∀ v, ¬ E v v) (L : Set V) {q : (V → V → ℝ) × (V → ℝ)}
    (hq : q ∈ Params E L) :
    ∃ p ∈ Params E Set.univ, ∃ d : V → ℝ, (∀ v, 0 < d v) ∧ (∀ v ∈ L, d v = 1) ∧
      ∀ i j, (∃ k ∈ L, ReflTransGen E j k) →
        compMatrix E p.1 p.2 i j = d i * compMatrix E q.1 q.2 i j * (d j)⁻¹ := by
  classical
  obtain ⟨a, l⟩ := q
  obtain ⟨ha, hl, hlz⟩ := hq
  simp only at ha hl hlz
  have hl0 : ∀ j, 0 ≤ l j := fun j => by
    by_cases hj : j ∈ L
    · exact (hl j hj).le
    · exact (hlz j hj).ge
  have hR := transient_exit (E := E) L
  obtain ⟨v, hv1, hv2⟩ := exists_vec hE ha hl0 hR (fun v => if v ∈ transient E L then -1 else 0)
  have hv1' : ∀ k, k ∉ transient E L → v k = 0 := fun k hk => by rw [hv1 k hk, if_neg hk]
  have hv2' : ∀ r ∈ transient E L, ∑ i, v i * compMatrix E a l i r = -1 :=
    fun r hr => by rw [hv2 r hr, if_pos hr]
  have hv0 : ∀ x, 0 ≤ v x :=
    nonneg_of_super hE ha hl0 hR (fun k hk => (hv1' k hk).ge)
      (fun r hr => by rw [hv2' r hr]; norm_num)
  -- a small enough `ε`
  obtain ⟨ε, hε, hεL⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ k ∈ L, ε * ∑ i, v i * compMatrix E a l i k < l k := by
    have h : ∀ k, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        k ∈ L → ε * ∑ i, v i * compMatrix E a l i k < l k := by
      intro k
      by_cases hk : k ∈ L
      · have hc : Filter.Tendsto (fun ε : ℝ => ε * ∑ i, v i * compMatrix E a l i k)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * ∑ i, v i * compMatrix E a l i k)) :=
          ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
        rw [zero_mul] at hc
        exact (hc.eventually_lt_const (hl k hk)).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h => absurd h hk
    obtain ⟨ε, h1, h2⟩ := ((Filter.eventually_all.mpr h).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  let d : V → ℝ := fun x => 1 + ε * v x
  have hdpos : ∀ x, 0 < d x := fun x => by
    have := mul_nonneg hε.le (hv0 x)
    simp only [d]; linarith
  have hd1 : ∀ k, k ∉ transient E L → d k = 1 := fun k hk => by simp [d, hv1' k hk]
  have hdA : ∀ j, ∑ i, d i * compMatrix E a l i j
      = -(l j) + ε * ∑ i, v i * compMatrix E a l i j := by
    intro j
    have h1 := vec_comp E hE a l (fun _ => 1) j
    simp only [sub_self, mul_zero, Finset.sum_const_zero, mul_one, one_mul, zero_sub] at h1
    simp only [d, add_mul, one_mul, Finset.sum_add_distrib, h1, Finset.mul_sum, mul_assoc]
  have hLR : ∀ v ∈ L, v ∉ transient E L := fun v hv h => h.1 hv
  refine ⟨(fun x y => d x * a x y * (d y)⁻¹,
      fun j => if ∃ k ∈ L, ReflTransGen E j k
        then (-∑ i, d i * compMatrix E a l i j) * (d j)⁻¹ else 1),
    ⟨fun i j hij => ?_, fun j _ => ?_, fun j hj => absurd (Set.mem_univ j) hj⟩, d, hdpos,
    fun v hv => hd1 v (hLR v hv), fun i j hj => ?_⟩
  · exact mul_pos (mul_pos (hdpos i) (ha i j hij)) (inv_pos.mpr (hdpos j))
  · by_cases hj : ∃ k ∈ L, ReflTransGen E j k
    · simp only [if_pos hj]
      refine mul_pos ?_ (inv_pos.mpr (hdpos j))
      rw [hdA]
      by_cases hjL : j ∈ L
      · linarith [hεL j hjL]
      · rw [hv2' j ⟨hjL, hj⟩, hlz j hjL]
        linarith
    · simp only [if_neg hj]
      exact one_pos
  · refine comp_rescale hE a l _ d hdpos j ?_ i
    simp only [if_pos hj]
    rw [mul_assoc, inv_mul_cancel₀ (hdpos j).ne', mul_one]

end Core

/-! ## Theorem A, every vertex reaches `L` -/

section TheoremA

variable {E : V → V → Prop} [DecidableRel E] {In Out L : Set V}

/-- **Theorem A (whole graph), pointwise, both directions.** -/
theorem theoremA_pointwise (hE : ∀ v, ¬ E v v) (hT : In ∪ Out ⊆ L)
    (hreach : ∀ v, ∃ k ∈ L, ReflTransGen E v k) :
    (∀ p ∈ Params E Set.univ, ∃ q ∈ Params E L,
      (compMatrix E q.1 q.2).charpoly = (compMatrix E p.1 p.2).charpoly ∧
      ∀ i ∈ In, ∀ j ∈ Out,
        coeffPoly (compMatrix E q.1 q.2) i j = coeffPoly (compMatrix E p.1 p.2) i j) ∧
    (∀ q ∈ Params E L, ∃ p ∈ Params E Set.univ,
      (compMatrix E p.1 p.2).charpoly = (compMatrix E q.1 q.2).charpoly ∧
      ∀ i ∈ In, ∀ j ∈ Out,
        coeffPoly (compMatrix E p.1 p.2) i j = coeffPoly (compMatrix E q.1 q.2) i j) := by
  constructor
  · intro p hp
    obtain ⟨q, hq, d, hd, hdL, h⟩ := full_to_reduced hE L hp
    exact ⟨q, hq, charpoly_conj d hd _ _ fun x y => h x y (hreach y), fun i hi j hj =>
      coeffPoly_conj d hd _ _ (fun x y => h x y (hreach y)) i j (hdL i (hT (Or.inl hi)))
        (hdL j (hT (Or.inr hj)))⟩
  · intro q hq
    obtain ⟨p, hp, d, hd, hdL, h⟩ := reduced_to_full hE L hq
    exact ⟨p, hp, charpoly_conj d hd _ _ fun x y => h x y (hreach y), fun i hi j hj =>
      coeffPoly_conj d hd _ _ (fun x y => h x y (hreach y)) i j (hdL i (hT (Or.inl hi)))
        (hdL j (hT (Or.inr hj)))⟩

/-- **Theorem A (whole graph).**  The full model and the model with leak set `L ⊇ In ∪ Out` have
the same set of input-output data over positive parameters. -/
theorem theoremA (hE : ∀ v, ¬ E v v) (hT : In ∪ Out ⊆ L)
    (hreach : ∀ v, ∃ k ∈ L, ReflTransGen E v k) :
    ioData E In Out '' Params E Set.univ = ioData E In Out '' Params E L := by
  obtain ⟨h1, h2⟩ := theoremA_pointwise hE hT hreach
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hc, hm⟩ := h1 p hp
    exact ⟨q, hq, Prod.ext hc (funext fun i => funext fun j => hm i i.2 j j.2)⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hc, hm⟩ := h2 q hq
    exact ⟨p, hp, Prod.ext hc (funext fun i => funext fun j => hm i i.2 j j.2)⟩

/-- Theorem A with literal minors (row `i` and column `j` removed), for any listing of `V`. -/
theorem theoremA_minor {m : ℕ} (e : V ≃ Fin (m + 1)) (hE : ∀ v, ¬ E v v) (hT : In ∪ Out ⊆ L)
    (hreach : ∀ v, ∃ k ∈ L, ReflTransGen E v k) :
    ioDataMinor e E In Out '' Params E Set.univ = ioDataMinor e E In Out '' Params E L := by
  have h : ioDataMinor e E In Out = (fun x : ℝ[X] × (In → Out → ℝ[X]) =>
      (x.1, fun (i : In) (j : Out) => (-1) ^ ((e i : ℕ) + (e j : ℕ)) * x.2 i j)) ∘
        ioData E In Out := by
    funext p
    simp only [ioDataMinor, ioData, Function.comp, minorPoly_eq_coeff]
  rw [h, Set.image_comp, Set.image_comp, theoremA hE hT hreach]

end TheoremA

/-! ## Theorem A, no reachability hypothesis -/

section General

variable {E : V → V → Prop} [DecidableRel E] {In Out L : Set V}

theorem ioDataGen_conj (hT : In ∪ Out ⊆ L) {p q : (V → V → ℝ) × (V → ℝ)} (d : V → ℝ)
    (hd : ∀ v, 0 < d v) (hdL : ∀ v ∈ L, d v = 1)
    (h : ∀ i j, (∃ k ∈ L, ReflTransGen E j k) →
      compMatrix E q.1 q.2 i j = d i * compMatrix E p.1 p.2 i j * (d j)⁻¹) :
    ioDataGen E In Out q = ioDataGen E In Out p := by
  funext j
  have hjL : j.1 ∈ L := hT (Or.inr j.2)
  have h' : ∀ x y, compMatrixOn E q j.1 x y
      = d x.1 * compMatrixOn E p j.1 x y * (d y.1)⁻¹ :=
    fun x y => h x.1 y.1 ⟨j.1, hjL, y.2⟩
  refine Prod.ext (charpoly_conj (fun x : reaches E j.1 => d x.1) (fun x => hd x.1) _ _ h') ?_
  funext i
  exact coeffPoly_conj (fun x : reaches E j.1 => d x.1) (fun x => hd x.1) _ _ h' i.1 _
    (hdL _ (hT (Or.inl i.2))) (hdL _ hjL)

/-- **Theorem A, Part 2.**  For any loopless finite directed graph, any `In`, `Out` and any
`L ⊇ In ∪ Out`, the full model and the model with leak set `L` have the same set of input-output
data over positive parameters.  Determinants for output `j` are taken on `H_j`. -/
theorem theoremA_general (hE : ∀ v, ¬ E v v) (hT : In ∪ Out ⊆ L) :
    ioDataGen E In Out '' Params E Set.univ = ioDataGen E In Out '' Params E L := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, d, hd, hdL, h⟩ := full_to_reduced hE L hp
    exact ⟨q, hq, ioDataGen_conj hT d hd hdL h⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, d, hd, hdL, h⟩ := reduced_to_full hE L hq
    exact ⟨p, hp, ioDataGen_conj hT d hd hdL h⟩

/-- The general theorem with literal minors, for any listings of the sets `H_j`. -/
theorem theoremA_general_minor {m : V → ℕ} (e : ∀ j, reaches E j ≃ Fin (m j + 1))
    (hE : ∀ v, ¬ E v v) (hT : In ∪ Out ⊆ L) :
    ioDataGenMinor E In Out e '' Params E Set.univ = ioDataGenMinor E In Out e '' Params E L := by
  have h : ioDataGenMinor E In Out e =
      (fun (x : (j : Out) → ℝ[X] × ({i : reaches E j.1 // i.1 ∈ In} → ℝ[X])) (j : Out) =>
        ((x j).1, fun i : {i : reaches E j.1 // i.1 ∈ In} =>
          (-1) ^ ((e j.1 i.1 : ℕ) + (e j.1 ⟨j.1, ReflTransGen.refl⟩ : ℕ)) * (x j).2 i)) ∘
        ioDataGen E In Out := by
    funext p j
    simp only [ioDataGenMinor, ioDataGen, Function.comp, minorPoly_eq_coeff]
  rw [h, Set.image_comp, Set.image_comp, theoremA_general hE hT]

/-- Any two leak sets containing `In ∪ Out` give the same input-output data. -/
theorem theoremA_two_leak_sets {L' : Set V} (hE : ∀ v, ¬ E v v) (hT : In ∪ Out ⊆ L)
    (hT' : In ∪ Out ⊆ L') :
    ioDataGen E In Out '' Params E L = ioDataGen E In Out '' Params E L' := by
  rw [← theoremA_general hE hT, ← theoremA_general hE hT']

end General

/-! ## The hypotheses can be met -/

section Example

omit [Fintype V] [DecidableEq V] in
/-- Every model has admissible parameters, so the sets in the theorems are never empty. -/
theorem params_nonempty (E : V → V → Prop) (L : Set V) : (Params E L).Nonempty := by
  classical
  exact ⟨(fun _ _ => 1, fun j => if j ∈ L then 1 else 0), fun _ _ _ => one_pos,
    fun j hj => by simp [hj], fun j hj => by simp [hj]⟩

/-- Two compartments, edges `0 → 1` and `1 → 0`. -/
def exE : Fin 2 → Fin 2 → Prop := fun j i => j ≠ i

instance : DecidableRel exE := fun j i => inferInstanceAs (Decidable (j ≠ i))

/-- `In = Out = L = {0}`: all hypotheses of `theoremA` hold, and `L` is not everything. -/
example : (∀ v, ¬ exE v v) ∧ (({0} : Set (Fin 2)) ∪ {0} ⊆ {0}) ∧
    (∀ v, ∃ k ∈ ({0} : Set (Fin 2)), ReflTransGen exE v k) ∧ ({0} : Set (Fin 2)) ≠ Set.univ := by
  refine ⟨fun v h => h rfl, by simp, fun v => ⟨0, rfl, ?_⟩, fun h => ?_⟩
  · by_cases hv : v = 0
    · rw [hv]
    · exact ReflTransGen.single hv
  · have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
    simp at this

/-- The theorem applied to that example. -/
example : ioData exE {0} {0} '' Params exE Set.univ = ioData exE {0} {0} '' Params exE {0} := by
  refine theoremA (fun v h => h rfl) (by simp) fun v => ⟨0, rfl, ?_⟩
  by_cases hv : v = 0
  · rw [hv]
  · exact ReflTransGen.single hv

/-- A concrete pair.  All rates and leaks `1` gives `!![-2, 1; 1, -2]`; the reduced model with
rates `a 1 0 = 1/2`, `a 0 1 = 2` and leaks `3/2, 0` gives `!![-2, 2; 1/2, -2]`. -/
example :
    compMatrix exE (fun _ _ => 1) (fun _ => 1) = !![-2, 1; 1, -2] ∧
    compMatrix exE !![0, 2; 1/2, 0] ![3/2, 0] = !![-2, 2; 1/2, -2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [compMatrix, exE, Fin.sum_univ_two] <;> norm_num

/-- The two parameter choices of that pair are admissible and have the same data. -/
example :
    ((fun _ _ => 1, fun _ => 1) ∈ Params exE Set.univ) ∧
    ((!![0, 2; 1/2, 0], ![3/2, 0]) ∈ Params exE {0}) ∧
    ioData exE {0} {0} (!![0, 2; 1/2, 0], ![3/2, 0])
      = ioData exE {0} {0} (fun _ _ => 1, fun _ => 1) := by
  refine ⟨⟨fun _ _ _ => one_pos, fun _ _ => one_pos, fun j hj => absurd (Set.mem_univ j) hj⟩,
    ⟨fun i j h => ?_, fun j hj => ?_, fun j hj => ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [exE] at h ⊢
  · rw [Set.mem_singleton_iff] at hj; subst hj; norm_num
  · fin_cases j <;> simp at hj ⊢
  · have hd : ∀ x, 0 < (![1, 1/2] : Fin 2 → ℝ) x := by
      intro x; fin_cases x <;> norm_num
    have h : ∀ x y, compMatrix exE !![0, 2; 1/2, 0] ![3/2, 0] x y
        = (![1, 1/2] : Fin 2 → ℝ) x * compMatrix exE (fun _ _ => 1) (fun _ => 1) x y
          * ((![1, 1/2] : Fin 2 → ℝ) y)⁻¹ := by
      intro x y
      fin_cases x <;> fin_cases y <;>
        simp [compMatrix, exE, Fin.sum_univ_two] <;> norm_num
    refine Prod.ext (charpoly_conj _ hd _ _ h) (funext fun i => funext fun j => ?_)
    have hi : i.1 = 0 := i.2
    have hj : j.1 = 0 := j.2
    exact coeffPoly_conj _ hd _ _ h i j (by rw [hi]; rfl) (by rw [hj]; rfl)

end Example

end ExtraLeaks

#print axioms ExtraLeaks.coeffPoly_eq_minor
#print axioms ExtraLeaks.theoremA_pointwise
#print axioms ExtraLeaks.theoremA
#print axioms ExtraLeaks.theoremA_minor
#print axioms ExtraLeaks.theoremA_general
#print axioms ExtraLeaks.theoremA_general_minor
#print axioms ExtraLeaks.theoremA_two_leak_sets
#print axioms ExtraLeaks.params_nonempty
