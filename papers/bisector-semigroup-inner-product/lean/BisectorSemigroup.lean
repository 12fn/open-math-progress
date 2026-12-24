import Mathlib

/-!
# The semigroup property of perpendicular bisectors and inner product spaces

Let `X` be a real normed space, not necessarily complete and possibly of infinite dimension.
For `a ≠ 0` let `L a`, `M a`, `H a` be the sets of the points `x` with `‖x - a‖ < ‖x‖`,
`‖x - a‖ = ‖x‖` and `‖x - a‖ > ‖x‖`, and let `S a = L a ∪ M a`.

Source of the questions: G. Zbaganu, "On the semi-group property of the perpendicular bisector in
a normed space", Axioms 11 (2022), no. 3, 125, Section 4 (three problems).

Contents, with the numbering of the paper:

* definitions of the sets and of the properties (M), (M°), (M0), (A), (B), (C);
* the statements `Theorem1` and `Theorem2`, and `Problem1`, `Problem2`, `Problem3` of the source;
* the proofs;
* `theorem1`, `theorem2`, `problem1`, `problem2`, `problem3` at the end of the file.

(M0) is called (M') in the paper.  The dimension is `Module.rank ℝ X`, a cardinal number.
The proof is written out for readers in Sections 2 and 3 of the paper.
-/

open Set Filter Topology

namespace BisectorSemigroup

variable {X : Type*} [NormedAddCommGroup X]

/-- `L a`: the points that are closer to `a` than to `0`. -/
def L (a : X) : Set X := {x | ‖x - a‖ < ‖x‖}
/-- `M a`: the perpendicular bisector of `0` and `a`. -/
def M (a : X) : Set X := {x | ‖x - a‖ = ‖x‖}
/-- `H a`: the points that are closer to `0` than to `a`. -/
def H (a : X) : Set X := {x | ‖x - a‖ > ‖x‖}
/-- `S a = L a ∪ M a`. -/
def S (a : X) : Set X := L a ∪ M a

variable (X)

/-- (M): every `S a` with `a ≠ 0` is closed under addition. -/
def PropM : Prop := ∀ a : X, a ≠ 0 → ∀ x ∈ S a, ∀ y ∈ S a, x + y ∈ S a
/-- (M°): every `L a` with `a ≠ 0` is closed under addition. -/
def PropMOpen : Prop := ∀ a : X, a ≠ 0 → ∀ x ∈ L a, ∀ y ∈ L a, x + y ∈ L a
/-- (M0), called (M') in the paper: `M a + M a ⊆ M a ∪ L a` for `a ≠ 0`. -/
def PropM0 : Prop := ∀ a : X, a ≠ 0 → ∀ x ∈ M a, ∀ y ∈ M a, x + y ∈ M a ∪ L a
/-- (A): if `x, y ∈ S a` and `x + y ∈ H a ∪ M a` then `x, y, x + y ∈ M a`. -/
def PropA : Prop := ∀ a : X, a ≠ 0 → ∀ x ∈ S a, ∀ y ∈ S a, x + y ∈ H a ∪ M a →
  x ∈ M a ∧ y ∈ M a ∧ x + y ∈ M a
/-- (B): if `x, y ∈ S a` and `x + y ∈ H a ∪ M a` then `x + y ∈ M a`. -/
def PropB : Prop := ∀ a : X, a ≠ 0 → ∀ x ∈ S a, ∀ y ∈ S a, x + y ∈ H a ∪ M a → x + y ∈ M a
/-- (C): there are no `x, y ∈ S a` with `x + y ∈ M a`, for `a ≠ 0`. -/
def PropC : Prop := ∀ a : X, a ≠ 0 → ¬ ∃ x ∈ S a, ∃ y ∈ S a, x + y ∈ M a

/-- The norm of `X` comes from an inner product: there is a symmetric bilinear form `B` with
`B x x = ‖x‖²`. -/
def IsInner (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧ ∀ x, B x x = ‖x‖ ^ 2

/-- **Theorem 1 of the paper.** If `dim X ≥ 3` and `L a + L a ⊆ L a` for every `a ≠ 0`, then the
norm of `X` comes from an inner product. -/
def Theorem1.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
    3 ≤ Module.rank ℝ X → PropMOpen X → IsInner X

/-- **Theorem 2 of the paper.** In every real normed space (A), (B), (C), (M) and (M0) are
equivalent.  They always hold if `dim X ≤ 1`.  They hold exactly for the strictly convex norms if
`dim X = 2`, and exactly for the norms that come from an inner product if `dim X ≥ 3`. -/
def Theorem2.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
    List.TFAE [PropA X, PropB X, PropC X, PropM X, PropM0 X] ∧
    (Module.rank ℝ X ≤ 1 → PropM X) ∧
    (Module.rank ℝ X = 2 → (PropM X ↔ StrictConvexSpace ℝ X)) ∧
    (3 ≤ Module.rank ℝ X → (PropM X ↔ IsInner X))

/-- Problem 1 of the source: in dimension at least 3, (M) implies an inner product. -/
def Problem1.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
    3 ≤ Module.rank ℝ X → PropM X → IsInner X

/-- Problem 2 of the source: (M) ⇔ (C). -/
def Problem2.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X], PropM X ↔ PropC X

/-- Problem 3 of the source: `M a + M a ⊆ M a ∪ L a` for all `a ≠ 0` implies (M). -/
def Problem3.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X], PropM0 X → PropM X

variable {X}

lemma mem_L {a x : X} : x ∈ L a ↔ ‖x - a‖ < ‖x‖ := Iff.rfl
lemma mem_M {a x : X} : x ∈ M a ↔ ‖x - a‖ = ‖x‖ := Iff.rfl
lemma mem_H {a x : X} : x ∈ H a ↔ ‖x‖ < ‖x - a‖ := Iff.rfl
lemma mem_S {a x : X} : x ∈ S a ↔ ‖x - a‖ ≤ ‖x‖ := by
  rw [le_iff_lt_or_eq]; rfl
lemma M_sub_S {a x : X} (h : x ∈ M a) : x ∈ S a := Or.inr h
lemma L_sub_S {a x : X} (h : x ∈ L a) : x ∈ S a := Or.inl h

lemma sub_mem_M {a x : X} (h : x ∈ M a) : a - x ∈ M a := by
  rw [mem_M] at *
  rw [show a - x - a = -x by abel, norm_neg, ← h, norm_sub_rev]

variable [NormedSpace ℝ X]

/-- `v` and `v + (t-1) a` lie between `v - a` and `v + t a`. -/
lemma combo1 (a v : X) {t : ℝ} (ht : 0 ≤ t) :
    v = (t / (1 + t)) • (v - a) + (1 / (1 + t)) • (v + t • a) := by
  have : (1 + t) ≠ 0 := by positivity
  match_scalars <;> field_simp <;> ring

lemma combo2 (a v : X) {t : ℝ} (ht : 0 ≤ t) :
    v + t • a - a = (1 / (1 + t)) • (v - a) + (t / (1 + t)) • (v + t • a) := by
  have : (1 + t) ≠ 0 := by positivity
  match_scalars <;> field_simp
  ring

lemma norm_combo_le {u v : X} {r p q : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) : ‖p • u + q • v‖ ≤ r := by
  have := convex_closedBall (0 : X) r (x := u) (by simpa using hu) (y := v) (by simpa using hv)
    hp hq hpq
  simpa using this

/-- Moving in the direction `a` does not leave `S a`. -/
lemma S_up {a x : X} (h : x ∈ S a) {t : ℝ} (ht : 0 ≤ t) : x + t • a ∈ S a := by
  rw [mem_S] at *
  have h1 : (0 : ℝ) < 1 + t := by positivity
  have hs : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp; ring
  have key : ‖x - a‖ ≤ ‖x + t • a‖ := by
    have h2 : ‖x‖ ≤ (t / (1 + t)) * ‖x - a‖ + (1 / (1 + t)) * ‖x + t • a‖ := by
      conv_lhs => rw [combo1 a x ht]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
    have h3 : (1 / (1 + t)) * ‖x - a‖ ≤ (1 / (1 + t)) * ‖x + t • a‖ := by
      have : (1 / (1 + t)) * ‖x - a‖ = ‖x - a‖ - (t / (1 + t)) * ‖x - a‖ := by
        field_simp; ring
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  rw [combo2 a x ht]
  exact norm_combo_le key le_rfl (by positivity) (by positivity) (by rw [add_comm]; exact hs)

/-- In a strictly convex space, moving from a point of `S a` in the direction `a` leads into
`L a`. -/
lemma S_up_strict [StrictConvexSpace ℝ X] {a x : X} (ha : a ≠ 0) (h : x ∈ S a) {t : ℝ}
    (ht : 0 < t) : x + t • a ∈ L a := by
  rw [mem_S] at h
  rw [mem_L]
  have hs : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp; ring
  have hne : x - a ≠ x + t • a := by
    intro he
    have : (1 + t) • a = 0 := by
      rw [show (1 + t) • a = (x + t • a) - (x - a) by module, he, sub_self]
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · exact ha h'
  have key : ‖x - a‖ ≤ ‖x + t • a‖ := by
    by_contra hc
    push Not at hc
    have := norm_combo_lt_of_ne (le_refl ‖x - a‖) hc.le hne
      (a := t / (1 + t)) (b := 1 / (1 + t)) (by positivity) (by positivity) hs
    rw [← combo1 a x ht.le] at this
    linarith
  rw [combo2 a x ht.le]
  exact norm_combo_lt_of_ne key le_rfl hne (by positivity) (by positivity)
    (by rw [add_comm]; exact hs)

/-- From a point of `H a` one reaches the bisector in the direction `a`. -/
lemma H_move {a x : X} (ha : a ≠ 0) (h : x ∈ H a) : ∃ t : ℝ, 0 < t ∧ x + t • a ∈ M a := by
  rw [mem_H] at h
  -- for a large integer `n` the point `x + n a` is in `S a`
  have hbig : ∃ n : ℕ, ‖x + (n : ℝ) • a - a‖ ≤ ‖x + (n : ℝ) • a‖ := by
    by_contra hc
    push Not at hc
    have hmono : ∀ n : ℕ, ‖x + (n : ℝ) • a‖ ≤ ‖x‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := hc (n + 1)
        rw [show x + ((n + 1 : ℕ) : ℝ) • a - a = x + (n : ℝ) • a by push_cast; module] at this
        exact this.le.trans ih
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖x‖ / ‖a‖)
    have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
    rw [div_lt_iff₀ ha'] at hn
    have h1 : ‖(n : ℝ) • a‖ ≤ ‖x + (n : ℝ) • a‖ + ‖x‖ := by
      calc ‖(n : ℝ) • a‖ = ‖(x + (n : ℝ) • a) - x‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    linarith [hmono n]
  obtain ⟨n, hn⟩ := hbig
  have hcont : ContinuousOn (fun t : ℝ => ‖x + t • a‖ - ‖x + t • a - a‖) (Icc 0 n) := by
    fun_prop
  have := intermediate_value_Icc (Nat.cast_nonneg n) hcont
  obtain ⟨t, ht, hte⟩ := this (show (0 : ℝ) ∈ Icc _ _ by
    constructor
    · simp only [zero_smul, add_zero]; linarith
    · linarith)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, ?_⟩
  · rintro rfl
    simp only [zero_smul, add_zero] at hte
    linarith
  · rw [mem_M]; linarith

/-- From a point of `S a` one reaches the bisector in the direction `-a`. -/
lemma S_move {a x : X} (ha : a ≠ 0) (h : x ∈ S a) : ∃ t : ℝ, 0 ≤ t ∧ x - t • a ∈ M a := by
  rcases h with h | h
  · have h' : a - x ∈ H a := by
      rw [mem_H, show a - x - a = -x by abel, norm_neg, norm_sub_rev]; exact h
    obtain ⟨t, ht, hm⟩ := H_move ha h'
    refine ⟨t, ht.le, ?_⟩
    have := sub_mem_M hm
    rwa [show a - (a - x + t • a) = x - t • a by abel] at this
  · exact ⟨0, le_rfl, by simpa using h⟩

/-! ### (C) ⇒ (A) ⇒ (B) ⇒ (M) ⇔ (M0) -/

theorem PropC.propA (h : PropC X) : PropA X := by
  intro a ha x hx y hy hxy
  exfalso
  rcases hxy with hH | hM
  · obtain ⟨t, ht, hm⟩ := H_move ha hH
    exact h a ha ⟨x + t • a, S_up hx ht.le, y, hy, by
      rwa [show x + t • a + y = x + y + t • a by abel]⟩
  · exact h a ha ⟨x, hx, y, hy, hM⟩

omit [NormedSpace ℝ X] in
theorem PropA.propB (h : PropA X) : PropB X := fun a ha x hx y hy hxy =>
  (h a ha x hx y hy hxy).2.2

omit [NormedSpace ℝ X] in
theorem PropB.propM (h : PropB X) : PropM X := by
  intro a ha x hx y hy
  rcases lt_trichotomy ‖x + y - a‖ ‖x + y‖ with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact Or.inr (h a ha x hx y hy (Or.inl h1))

/-- Problem 3 of the source. -/
theorem propM_iff_propM0 : PropM X ↔ PropM0 X := by
  constructor
  · intro h a ha x hx y hy
    exact (h a ha x (M_sub_S hx) y (M_sub_S hy)).symm
  · intro h a ha x hx y hy
    obtain ⟨s, hs, hxs⟩ := S_move ha hx
    obtain ⟨t, ht, hyt⟩ := S_move ha hy
    have := S_up (h a ha _ hxs _ hyt).symm (add_nonneg hs ht)
    rwa [show x - s • a + (y - t • a) + (s + t) • a = x + y by module] at this

/-! ### (M) implies strict convexity and (M°) -/

theorem PropM.strictConvexSpace (h : PropM X) : StrictConvexSpace ℝ X := by
  refine StrictConvexSpace.of_norm_add_ne_two fun u v hu hv huv he => ?_
  have hb : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  have h1 : u + v ∈ S (v - u) := by
    rw [mem_S, show u + v - (v - u) = (2 : ℝ) • u by module, norm_smul, hu, he]; norm_num
  have h2 : -(u + v) ∈ S (v - u) := by
    rw [mem_S, show -(u + v) - (v - u) = (-2 : ℝ) • v by module, norm_smul, hv, norm_neg (u + v), he]
    norm_num
  have h3 := h _ hb _ h1 _ h2
  rw [mem_S, add_neg_cancel, zero_sub, norm_neg, norm_zero] at h3
  exact hb (norm_le_zero_iff.1 h3)

lemma L_down {a x : X} (h : x ∈ L a) : ∀ᶠ s : ℝ in 𝓝[>] 0, x - s • a ∈ L a := by
  have hc : ContinuousAt (fun s : ℝ => ‖x - s • a‖ - ‖x - s • a - a‖) 0 := by fun_prop
  have h0 : (0 : ℝ) < ‖x - (0 : ℝ) • a‖ - ‖x - (0 : ℝ) • a - a‖ := by
    rw [mem_L] at h; simpa using h
  filter_upwards [(hc.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds] with s hs
  rw [mem_L]; linarith

theorem PropM.propMOpen (h : PropM X) : PropMOpen X := by
  have := h.strictConvexSpace
  intro a ha x hx y hy
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (((L_down hx).and (L_down hy)).and self_mem_nhdsWithin).exists
  have h3 : 0 < s := h3
  have := S_up_strict ha (h a ha _ (L_sub_S h1) _ (L_sub_S h2)) (t := 2 * s) (by linarith)
  rwa [show x - s • a + (y - s • a) + (2 * s) • a = x + y by module] at this

/-! ### Exact counterexamples in dimension 3 -/

private lemma vec_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-- `ℝ³` with the maximum norm does not have (M°). -/
theorem not_propMOpen_max : ¬ PropMOpen (Fin 3 → ℝ) := by
  intro h
  have key : ∀ (v : Fin 3 → ℝ) (r : ℝ), ‖v‖ < r ↔ 0 < r ∧ (|v 0| < r ∧ |v 1| < r ∧ |v 2| < r) := by
    intro v r
    constructor
    · intro hv
      have h0 : 0 < r := (norm_nonneg v).trans_lt hv
      exact ⟨h0, by simpa [pi_norm_lt_iff h0, Fin.forall_fin_succ] using hv⟩
    · rintro ⟨h0, hv⟩
      simpa [pi_norm_lt_iff h0, Fin.forall_fin_succ] using hv
  have n1 : ∀ (v : Fin 3 → ℝ), ‖v‖ = max |v 0| (max |v 1| |v 2|) := by
    intro v
    refine eq_of_forall_gt_iff fun r => ?_
    rw [key, max_lt_iff, max_lt_iff]
    exact ⟨fun h => h.2, fun h => ⟨(abs_nonneg _).trans_lt h.1, h⟩⟩
  have := h ![1, 1, 1] (by intro he; simpa using congrFun he 0) ![-2, -2, 4]
    (by rw [mem_L, n1, n1]; norm_num [vec_two, abs_of_pos, abs_of_neg]) ![-2, 4, -2]
    (by rw [mem_L, n1, n1]; norm_num [vec_two, abs_of_pos, abs_of_neg])
  rw [mem_L, n1, n1] at this
  norm_num [vec_two, abs_of_pos, abs_of_neg] at this

/-- `ℝ³` with the `ℓ₁` norm does not have (M°). -/
theorem not_propMOpen_l1 : ¬ PropMOpen (PiLp 1 (fun _ : Fin 3 => ℝ)) := by
  intro h
  have n1 : ∀ (v : PiLp 1 (fun _ : Fin 3 => ℝ)), ‖v‖ = |v 0| + |v 1| + |v 2| := by
    intro v
    simp [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
  have := h (WithLp.toLp 1 ![1, 1, 1]) (by intro he; simpa using congrArg (fun v => v 0) he)
    (WithLp.toLp 1 ![-4, 1, 1])
    (by rw [mem_L, n1, n1]; norm_num [vec_two, abs_of_pos, abs_of_neg]) (WithLp.toLp 1 ![1, -4, 1])
    (by rw [mem_L, n1, n1]; norm_num [vec_two, abs_of_pos, abs_of_neg])
  rw [mem_L, n1, n1] at this
  norm_num [vec_two, abs_of_pos, abs_of_neg] at this

theorem not_propM_max : ¬ PropM (Fin 3 → ℝ) := fun h => not_propMOpen_max h.propMOpen
theorem not_propM_l1 : ¬ PropM (PiLp 1 (fun _ : Fin 3 => ℝ)) := fun h =>
  not_propMOpen_l1 h.propMOpen

/-! ### The plane: strict convexity implies (C) (Theorem 2 of the source) -/

section Plane

variable [StrictConvexSpace ℝ X]

/-- (ii) of the paper: stretching a point of the bisector leads into `L a`. -/
lemma smul_mem_L {a x : X} (ha : a ≠ 0) (h : x ∈ M a) {c : ℝ} (hc : 1 < c) : c • x ∈ L a := by
  rw [mem_M] at h
  rw [mem_L]
  have h0 : 0 < c := by linarith
  have hne : x ≠ x - a := by
    intro he; exact ha (by simpa using he.symm)
  have h1 := norm_combo_lt_of_ne (le_refl ‖x‖) h.le hne (a := 1 - 1 / c) (b := 1 / c)
    (by rw [sub_pos, div_lt_one h0]; exact hc) (by positivity) (by ring)
  have h2 : c • x - a = c • ((1 - 1 / c) • x + (1 / c) • (x - a)) := by
    match_scalars <;> field_simp
    ring
  rw [h2, norm_smul, norm_smul]
  exact mul_lt_mul_of_pos_left h1 (norm_pos_iff.2 h0.ne')

variable {a : X} {φ : X →ₗ[ℝ] ℝ}

/-- The case where both coordinates are positive. -/
lemma plane_pos (ha : a ≠ 0) (hφa : φ a = 0) (hφ : ∀ v, φ v = 0 → ∃ k : ℝ, v = k • a)
    {x y : X} (hx : x ∈ M a) (hy : y ∈ M a) (hxy : 0 < φ x * φ y) : x + y ∈ L a := by
  have hx0 : φ x ≠ 0 := by rintro h; simp [h] at hxy
  have hy0 : φ y ≠ 0 := by rintro h; simp [h] at hxy
  set s := φ x with hs
  set r := φ y with hr
  have hsr : s + r ≠ 0 := by
    intro h
    have : r = -s := by linarith
    rw [this] at hxy
    nlinarith [sq_nonneg s]
  have h1 : 1 < (s + r) / s := by
    rw [add_div, div_self hx0]
    have : 0 < r / s := by
      rw [show r / s = (s * r) / s ^ 2 by field_simp]
      exact div_pos hxy (by positivity)
    linarith
  have h2 : 1 < (s + r) / r := by
    rw [add_div, div_self hy0]
    have : 0 < s / r := by
      rw [show s / r = (s * r) / r ^ 2 by field_simp]
      exact div_pos hxy (by positivity)
    linarith
  have hX := smul_mem_L ha hx h1
  have hY := smul_mem_L ha hy h2
  have hp : 0 < s / (s + r) := by
    rw [← inv_div]; exact inv_pos.2 (by linarith)
  have hq : 0 < r / (s + r) := by
    rw [← inv_div]; exact inv_pos.2 (by linarith)
  by_contra hc
  -- `x + y + t a` is on the bisector for some `t ≥ 0`
  have hz : ∃ t : ℝ, 0 ≤ t ∧ x + y + t • a ∈ M a := by
    rcases lt_trichotomy ‖x + y - a‖ ‖x + y‖ with h | h | h
    · exact absurd h hc
    · exact ⟨0, le_rfl, by rw [zero_smul, add_zero]; exact h⟩
    · obtain ⟨t, ht, h'⟩ := H_move ha h
      exact ⟨t, ht.le, h'⟩
  obtain ⟨t, ht, hz⟩ := hz
  -- a point of `L a` over the same coordinate is strictly above the bisector
  have cmp : ∀ v ∈ L a, φ v = s + r → ∃ k : ℝ, 0 < k ∧ v = x + y + t • a + k • a := by
    intro v hv hφv
    obtain ⟨k, hk⟩ := hφ (v - (x + y + t • a)) (by simp [hφv, hφa, ← hs, ← hr])
    refine ⟨k, ?_, by rw [← hk]; abel⟩
    by_contra hk0
    push Not at hk0
    have h3 : x + y + t • a ∈ L a ∨ x + y + t • a = v := by
      rcases hk0.lt_or_eq with h | h
      · left
        have := S_up_strict ha (L_sub_S hv) (t := -k) (by linarith)
        rwa [show v + (-k) • a = x + y + t • a by
          rw [neg_smul, ← hk]; abel] at this
      · right
        rw [h, zero_smul, sub_eq_zero] at hk; exact hk.symm
    have h4 : x + y + t • a ∈ L a := by
      rcases h3 with h | h
      · exact h
      · rwa [h]
    rw [mem_L] at h4; rw [mem_M] at hz; linarith
  obtain ⟨k, hk, hk'⟩ := cmp _ hX (by simp [← hs]; field_simp)
  obtain ⟨l, hl, hl'⟩ := cmp _ hY (by simp [← hr]; field_simp)
  have e1 : x + y = x + y + t • a + ((s / (s + r)) * k + (r / (s + r)) * l) • a := by
    calc x + y = (s / (s + r)) • (((s + r) / s) • x) + (r / (s + r)) • (((s + r) / r) • y) := by
          match_scalars <;> field_simp
      _ = _ := by
          rw [hk', hl']
          match_scalars <;> field_simp
          ring
  have e2 : (t + ((s / (s + r)) * k + (r / (s + r)) * l)) • a = 0 := by
    have : (t + ((s / (s + r)) * k + (r / (s + r)) * l)) • a
      = (x + y + t • a + ((s / (s + r)) * k + (r / (s + r)) * l) • a) - (x + y) := by module
    rw [this, ← e1, sub_self]
  rcases smul_eq_zero.1 e2 with h | h
  · have : 0 < (s / (s + r)) * k + (r / (s + r)) * l := by positivity
    linarith
  · exact ha h

lemma plane_M (ha : a ≠ 0) (hφa : φ a = 0) (hφ : ∀ v, φ v = 0 → ∃ k : ℝ, v = k • a)
    {x y : X} (hx : x ∈ M a) (hy : y ∈ M a) : x + y ∈ L a := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  -- two points of the bisector with the same coordinate are equal
  have uniq : ∀ u ∈ M a, ∀ v ∈ M a, φ u = φ v → u = v := by
    intro u hu v hv huv
    obtain ⟨k, hk⟩ := hφ (u - v) (by simp [huv])
    rcases lt_trichotomy k 0 with h | h | h
    · have := S_up_strict ha (M_sub_S hu) (t := -k) (by linarith)
      rw [show u + (-k) • a = v by rw [neg_smul, ← hk]; abel] at this
      rw [mem_L] at this; rw [mem_M] at hv; linarith
    · rw [h, zero_smul, sub_eq_zero] at hk; exact hk
    · have := S_up_strict ha (M_sub_S hv) h
      rw [← hk, add_sub_cancel, mem_L] at this
      rw [mem_M] at hu; linarith
  have half : (1 / 2 : ℝ) • a ∈ M a := by
    rw [mem_M, show (1 / 2 : ℝ) • a - a = -((1 / 2 : ℝ) • a) by module, norm_neg]
  rcases eq_or_ne (φ x) 0 with hx0 | hx0
  · rw [uniq x hx _ half (by simp [hx0, hφa]), add_comm]
    exact S_up_strict ha (M_sub_S hy) (by norm_num)
  rcases eq_or_ne (φ y) 0 with hy0 | hy0
  · rw [uniq y hy _ half (by simp [hy0, hφa])]
    exact S_up_strict ha (M_sub_S hx) (by norm_num)
  rcases (mul_ne_zero hx0 hy0).lt_or_gt with hneg | hpos
  swap
  · exact plane_pos ha hφa hφ hx hy hpos
  -- different signs
  have main : ∀ u ∈ M a, ∀ v ∈ M a, φ u * φ v < 0 → 0 < (φ u + φ v) * φ u → u + v ∈ L a := by
    intro u hu v hv h1 h2
    by_contra hc
    have hz : ∃ t : ℝ, 0 ≤ t ∧ u + v + t • a ∈ M a := by
      rcases lt_trichotomy ‖u + v - a‖ ‖u + v‖ with h | h | h
      · exact absurd h hc
      · exact ⟨0, le_rfl, by rw [zero_smul, add_zero]; exact h⟩
      · obtain ⟨t, ht, h'⟩ := H_move ha h
        exact ⟨t, ht.le, h'⟩
    obtain ⟨t, ht, hz⟩ := hz
    have h3 := plane_pos ha hφa hφ (sub_mem_M hz) hv (by
      simp only [map_sub, map_add, map_smul, hφa, smul_zero, add_zero, zero_sub]
      have : 0 < φ u ^ 2 := by
        have : φ u ≠ 0 := by rintro h; simp [h] at h1
        positivity
      by_contra hcon
      push Not at hcon
      have h5 : 0 ≤ (φ u + φ v) * φ v := by linarith
      nlinarith [mul_pos_of_neg_of_neg h1 h1, mul_nonneg h5 h2.le, sq_nonneg (φ u + φ v)])
    have h4 := S_up_strict ha (L_sub_S h3) (t := t + 1) (by linarith)
    have h5 := S_up (M_sub_S (sub_mem_M hu)) ht
    -- `a - (u+v+ta) + v = a - u - t a`
    have h6 : a - (u + v + t • a) + v = a - u - t • a := by abel
    rw [h6] at h3
    have h7 := sub_mem_M hu
    rcases ht.eq_or_lt with h | h
    · rw [← h, zero_smul, sub_zero, mem_L] at h3
      rw [mem_M] at h7; linarith
    · have := S_up_strict ha (L_sub_S h3) h
      rw [sub_add_cancel, mem_L] at this
      rw [mem_M] at h7; linarith
  rcases lt_trichotomy (φ x + φ y) 0 with h | h | h
  · rcases lt_or_gt_of_ne hx0 with h1 | h1
    · exact main x hx y hy hneg (mul_pos_of_neg_of_neg h h1)
    · have h2 : φ y < 0 := by nlinarith
      rw [add_comm]
      exact main y hy x hx (by linarith) (mul_pos_of_neg_of_neg (by linarith) h2)
  · have := uniq y hy (a - x) (sub_mem_M hx) (by simp [hφa]; linarith)
    rw [this, add_sub_cancel, mem_L]; simpa using ha
  · rcases lt_or_gt_of_ne hx0 with h1 | h1
    · have h2 : 0 < φ y := by nlinarith
      rw [add_comm]
      exact main y hy x hx (by linarith) (mul_pos (by linarith) h2)
    · exact main x hx y hy hneg (mul_pos h h1)

end Plane

/-- In dimension at most 2 every line is the kernel of a linear functional. -/
lemma exists_functional (hdim : Module.rank ℝ X ≤ 2) {a : X} (ha : a ≠ 0) :
    ∃ φ : X →ₗ[ℝ] ℝ, φ a = 0 ∧ ∀ v, φ v = 0 → ∃ k : ℝ, v = k • a := by
  have hfin : Module.Finite ℝ X :=
    Module.rank_lt_aleph0_iff.1 (hdim.trans_lt (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2)))
  have hfr : Module.finrank ℝ X ≤ 2 := Module.finrank_le_of_rank_le (by exact_mod_cast hdim)
  by_cases h : ∀ v : X, ∃ k : ℝ, v = k • a
  · exact ⟨0, by simp, fun v _ => h v⟩
  push Not at h
  obtain ⟨b, hb⟩ := h
  have hli : LinearIndependent ℝ ![a, b] := by
    rw [LinearIndependent.pair_iff' ha]
    exact fun k hk => hb k hk.symm
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ X := by
    refine le_antisymm hli.fintype_card_le_finrank (by simpa using hfr)
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ⇑B = ![a, b] := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨B.coord 1, ?_, fun v hv => ⟨B.coord 0 v, ?_⟩⟩
  · have : B 0 = a := by rw [hB]; rfl
    rw [← this]; simp
  · have := B.sum_repr v
    rw [Fin.sum_univ_two] at this
    have h1 : B.repr v 1 = 0 := hv
    rw [h1, zero_smul, add_zero, hB] at this
    exact this.symm

/-- Theorem 2 of the source, also in dimension 0 and 1. -/
theorem propC_of_strictConvexSpace [StrictConvexSpace ℝ X] (hdim : Module.rank ℝ X ≤ 2) :
    PropC X := by
  rintro a ha ⟨x, hx, y, hy, hxy⟩
  obtain ⟨φ, h1, h2⟩ := exists_functional hdim ha
  obtain ⟨s, hs, hxs⟩ := S_move ha hx
  obtain ⟨t, ht, hyt⟩ := S_move ha hy
  have h3 := S_up (L_sub_S (plane_M ha h1 h2 hxs hyt)) (add_nonneg hs ht)
  have h4 : x + y ∈ L a := by
    rcases (add_nonneg hs ht).eq_or_lt with h | h
    · have := plane_M ha h1 h2 hxs hyt
      rwa [show x - s • a + (y - t • a) = x + y - (s + t) • a by module, ← h, zero_smul,
        sub_zero] at this
    · have := S_up_strict ha (L_sub_S (plane_M ha h1 h2 hxs hyt)) h
      rwa [show x - s • a + (y - t • a) + (s + t) • a = x + y by module] at this
  rw [mem_L] at h4; rw [mem_M] at hxy; linarith

/-- (M) ⇔ (C) ⇔ strictly convex in dimension at most 2. -/
theorem propM_iff_propC_of_rank_le_two (hdim : Module.rank ℝ X ≤ 2) : PropM X ↔ PropC X :=
  ⟨fun h => have := h.strictConvexSpace; propC_of_strictConvexSpace hdim,
    fun h => h.propA.propB.propM⟩

theorem propM_iff_strictConvexSpace_of_rank_le_two (hdim : Module.rank ℝ X ≤ 2) :
    PropM X ↔ StrictConvexSpace ℝ X :=
  ⟨fun h => h.strictConvexSpace,
    fun _ => (propC_of_strictConvexSpace hdim).propA.propB.propM⟩

/-- The plane. -/
theorem propC_of_finrank_eq_two [StrictConvexSpace ℝ X] (hdim : Module.finrank ℝ X = 2) :
    PropC X := by
  have : Module.Finite ℝ X := Module.finite_of_finrank_pos (by omega)
  exact propC_of_strictConvexSpace (by rw [← Module.finrank_eq_rank, hdim]; norm_num)

/-! ### Dimension at least 3: (M) implies an inner product -/

/-- Birkhoff-James orthogonality `x ⊥ a`. -/
def Perp (x a : X) : Prop := ∀ t : ℝ, ‖x‖ ≤ ‖x + t • a‖

lemma Perp.smul_left {x a : X} (h : Perp x a) (c : ℝ) : Perp (c • x) a := by
  intro t
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have := mul_le_mul_of_nonneg_left (h (c⁻¹ * t)) (norm_nonneg c)
    rwa [← norm_smul, ← norm_smul, smul_add, smul_smul, mul_inv_cancel_left₀ hc] at this

/-- (M) makes orthogonality additive on the left. -/
lemma PropM.perp_add (h : PropM X) {x y a : X} (hx : Perp x a) (hy : Perp y a) :
    Perp (x + y) a := by
  rcases eq_or_ne a 0 with rfl | ha
  · intro t; simp
  have step : ∀ ε : ℝ, ‖x + y + ε • a‖ ≤ ‖x + y + (2 * ε) • a‖ := by
    intro ε
    rcases eq_or_ne ε 0 with rfl | hε
    · simp
    have hεa : ε • a ≠ 0 := smul_ne_zero hε ha
    have h1 : x + ε • a ∈ S (ε • a) := by rw [mem_S, add_sub_cancel_right]; exact hx ε
    have h2 : y + ε • a ∈ S (ε • a) := by rw [mem_S, add_sub_cancel_right]; exact hy ε
    have h3 := h _ hεa _ h1 _ h2
    rw [mem_S] at h3
    rwa [show x + ε • a + (y + ε • a) - ε • a = x + y + ε • a by module,
      show x + ε • a + (y + ε • a) = x + y + (2 * ε) • a by module] at h3
  intro t
  have hn : ∀ n : ℕ, ‖x + y + (t * (1 / 2) ^ n) • a‖ ≤ ‖x + y + t • a‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine (step _).trans (le_of_eq_of_le ?_ ih)
      rw [show 2 * (t * (1 / 2 : ℝ) ^ (n + 1)) = t * (1 / 2) ^ n by rw [pow_succ]; ring]
  have hlim : Tendsto (fun n : ℕ => ‖x + y + (t * (1 / 2 : ℝ) ^ n) • a‖) atTop
      (𝓝 ‖x + y + (t * 0) • a‖) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    exact (((this.const_mul t).smul_const a).const_add (x + y)).norm
  have := le_of_tendsto' hlim hn
  simpa using this

/-- Orthogonality can be tested for small `t > 0` and `t < 0`. -/
lemma perp_of_local {x a : X} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, |t| < δ → ‖x‖ ≤ ‖x + t • a‖) : Perp x a := by
  intro t
  obtain ⟨μ, hμ0, hμ1, hμ⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ |μ * t| < δ := by
    refine ⟨min 1 (δ / (2 * (|t| + 1))), by positivity, min_le_left _ _, ?_⟩
    rw [abs_mul, abs_of_pos (by positivity)]
    calc min 1 (δ / (2 * (|t| + 1))) * |t| ≤ δ / (2 * (|t| + 1)) * |t| := by
          gcongr; exact min_le_right _ _
      _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg t]
  have h1 := h _ hμ
  rw [show x + (μ * t) • a = (1 - μ) • x + μ • (x + t • a) by module] at h1
  have h2 := h1.trans (norm_add_le _ _)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hμ0.le] at h2
  have h3 : μ * ‖x‖ ≤ μ * ‖x + t • a‖ := by linarith
  exact le_of_mul_le_mul_left h3 hμ0

lemma convexOn_line (p z : X) : ConvexOn ℝ univ (fun t : ℝ => ‖p + t • z‖) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
  have : p + (a • s + b • t) • z = a • (p + s • z) + b • (p + t • z) := by
    simp only [smul_eq_mul]
    calc p + (a * s + b * t) • z = (a + b) • p + (a * s + b * t) • z := by rw [hab, one_smul]
      _ = _ := by module
  simp only [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl

/-- The right derivative of a convex function is a subgradient. -/
lemma exists_right_subgradient {ρ : ℝ → ℝ} (hρ : ConvexOn ℝ univ ρ) (x : ℝ) :
    ∃ c : ℝ, Tendsto (slope ρ x) (𝓝[>] x) (𝓝 c) ∧ ∀ u, ρ x + c * (u - x) ≤ ρ u := by
  have hd := hρ.hasDerivWithinAt_rightDeriv_of_mem_interior (x := x) (by simp)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd
  refine ⟨_, ht, fun u => ?_⟩
  rcases lt_trichotomy u x with h | rfl | h
  · have h1 : slope ρ x u ≤ derivWithin ρ (Ioi x) x := by
      refine ge_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hv : x < v := hv
      exact hρ.slope_mono (mem_univ x) ⟨mem_univ u, h.ne⟩ ⟨mem_univ v, hv.ne'⟩ (h.trans hv).le
    rw [slope_def_field, div_le_iff_of_neg (by linarith)] at h1
    linarith
  · simp
  · have h1 := hρ.rightDeriv_le_slope_of_mem_interior (x := x) (by simp) (mem_univ u) h
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    linarith

/-- Main step.  Let `E` be a hyperplane such that `w` is orthogonal to `E`, and let the segment
from `p` to `p + z` be in `E` and avoid `0`.  Then `‖w + v/‖v‖‖` does not decrease along it. -/
lemma mono_step (hadd : ∀ x y a : X, Perp x a → Perp y a → Perp (x + y) a)
    (E : Submodule ℝ X) {w : X} (hw : ∀ a ∈ E, Perp w a) {p z : X} (hp : p ∈ E) (hz : z ∈ E)
    (hne : ∀ t : ℝ, p + t • z ≠ 0) :
    ‖w + ‖p‖⁻¹ • p‖ ≤ ‖w + ‖p + z‖⁻¹ • (p + z)‖ := by
  set ρ : ℝ → ℝ := fun t => ‖p + t • z‖ with hρ
  have hρpos : ∀ t, 0 < ρ t := fun t => norm_pos_iff.2 (hne t)
  have hρc : Continuous ρ := by fun_prop
  set K : ℝ → ℝ := fun t => ‖w + (ρ t)⁻¹ • (p + t • z)‖ with hK
  have hKc : Continuous K := by
    have : Continuous fun t => (ρ t)⁻¹ := hρc.inv₀ fun t => (hρpos t).ne'
    fun_prop
  have key : ∀ x c : ℝ, (∀ u, ρ x + c * (u - x) ≤ ρ u) →
      ∀ u, K x - (ρ u - ρ x - c * (u - x)) / ρ u ≤ K u := by
    intro x c hc u
    have hx := hρpos x
    have hu := hρpos u
    set y := p + x • z with hy
    have hyE : y ∈ E := E.add_mem hp (E.smul_mem _ hz)
    have hyn : ‖y‖ = ρ x := rfl
    set b := z - (c / ρ x) • y with hb
    have hbE : b ∈ E := E.sub_mem hz (E.smul_mem _ hyE)
    -- `y ⊥ b`
    have hyb : Perp y b := by
      refine perp_of_local (δ := ρ x / (|c| + 1)) (by positivity) fun t ht => ?_
      have hk : 0 < 1 - t * (c / ρ x) := by
        have h1 : |t * c| < ρ x := by
          rw [lt_div_iff₀ (by positivity)] at ht
          rw [abs_mul]; nlinarith [abs_nonneg t, abs_nonneg c]
        have h2 : t * (c / ρ x) = (t * c) / ρ x := by ring
        rw [h2, sub_pos, div_lt_one hx]
        exact (le_abs_self _).trans_lt h1
      set k := 1 - t * (c / ρ x) with hkdef
      have h1 : y + t • b = k • (p + (x + t / k) • z) := by
        have h0 : k * (x + t / k) = k * x + t := by field_simp
        rw [smul_add, smul_smul, h0, hb, hy, hkdef]; module
      have h2 := hc (x + t / k)
      rw [h1, norm_smul, Real.norm_of_nonneg hk.le, hyn]
      have h3 := mul_le_mul_of_nonneg_left h2 hk.le
      have h4 : k * (ρ x + c * (x + t / k - x)) = ρ x := by
        have : k * (ρ x + c * (x + t / k - x)) = k * ρ x + c * t := by field_simp; ring
        rw [this, hkdef]; field_simp; ring
      rw [h4] at h3
      exact h3
    set k := 1 + (u - x) * (c / ρ x) with hkdef
    have h1 : w + (ρ u)⁻¹ • (p + u • z)
        = (w + ((ρ u)⁻¹ * k) • y) + ((ρ u)⁻¹ * (u - x)) • b := by
      rw [hb, hy, hkdef]; module
    have h2 : ‖w + ((ρ u)⁻¹ * k) • y‖ ≤ K u := by
      simp only [hK]; rw [h1]
      exact hadd _ _ _ (hw b hbE) (hyb.smul_left _) _
    have h3 : K x ≤ ‖w + ((ρ u)⁻¹ * k) • y‖ + ‖((ρ x)⁻¹ - (ρ u)⁻¹ * k) • y‖ := by
      have : w + (ρ x)⁻¹ • (p + x • z)
          = (w + ((ρ u)⁻¹ * k) • y) + ((ρ x)⁻¹ - (ρ u)⁻¹ * k) • y := by rw [← hy]; module
      simp only [hK]; rw [this]; exact norm_add_le _ _
    have h4 : ‖((ρ x)⁻¹ - (ρ u)⁻¹ * k) • y‖ = (ρ u - ρ x - c * (u - x)) / ρ u := by
      rw [norm_smul, hyn, ← abs_of_pos hx, Real.norm_eq_abs, ← abs_mul, abs_of_pos hx]
      have : ((ρ x)⁻¹ - (ρ u)⁻¹ * k) * ρ x = (ρ u - ρ x - c * (u - x)) / ρ u := by
        rw [hkdef]; field_simp; ring
      rw [this, abs_of_nonneg]
      exact div_nonneg (by linarith [hc u]) hu.le
    linarith
  have hmono := image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => -K t) (a := 0)
    (b := 1) (B := fun _ => -K 0) (B' := fun _ => 0) hKc.neg.continuousOn le_rfl
    continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) (by
      intro x _ r hr
      obtain ⟨c, hc, hc'⟩ := exists_right_subgradient (convexOn_line p z) x
      have hc : Tendsto (slope ρ x) (𝓝[>] x) (𝓝 c) := hc
      have hlim : Tendsto (fun u => (slope ρ x u - c) / ρ u) (𝓝[>] x) (𝓝 ((c - c) / ρ x)) :=
        (hc.sub_const c).div (hρc.continuousAt.mono_left nhdsWithin_le_nhds) (hρpos x).ne'
      rw [sub_self, zero_div] at hlim
      refine Eventually.frequently ?_
      filter_upwards [hlim.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with u hu hxu
      have hxu : 0 < u - x := sub_pos.2 hxu
      refine lt_of_le_of_lt ?_ hu
      have h1 := key x c hc' u
      have h2 : (slope ρ x u - c) / ρ u = ((ρ u - ρ x - c * (u - x)) / ρ u) / (u - x) := by
        have := (hρpos u).ne'
        rw [slope_def_field]; field_simp
      rw [h2, slope_def_field]
      gcongr
      linarith)
  have := hmono (show (1 : ℝ) ∈ Icc 0 1 by simp)
  simp only [hK, hρ, zero_smul, add_zero, one_smul] at this
  linarith

/-- `f` is the coordinate of a norm-preserving linear reflection in the direction `w`. -/
def Refl (w : X) (f : X →ₗ[ℝ] ℝ) : Prop := f w = 1 ∧ ∀ x, ‖x - (2 * f x) • w‖ = ‖x‖

/-- In dimension at least 3 left additivity of orthogonality gives a norm-preserving reflection
in every direction. -/
lemma exists_refl (hadd : ∀ x y a : X, Perp x a → Perp y a → Perp (x + y) a)
    (hdim : 3 ≤ Module.rank ℝ X) {w : X} (hw : w ≠ 0) : ∃ f : X →ₗ[ℝ] ℝ, Refl w f := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨g, hg1, hgw⟩ := exists_dual_vector ℝ w hwn.ne'
  have hgw : g w = ‖w‖ := by simpa using hgw
  set E : Submodule ℝ X := LinearMap.ker (g : X →ₗ[ℝ] ℝ) with hE
  have memE : ∀ v, v ∈ E ↔ g v = 0 := fun v => by rw [hE, LinearMap.mem_ker]; rfl
  have hwE : ∀ a ∈ E, Perp w a := by
    intro a ha t
    calc ‖w‖ = g (w + t • a) := by rw [map_add, map_smul, (memE a).1 ha, hgw]; simp
      _ ≤ ‖g (w + t • a)‖ := Real.le_norm_self _
      _ ≤ ‖g‖ * ‖w + t • a‖ := g.le_opNorm _
      _ = ‖w + t • a‖ := by rw [hg1, one_mul]
  -- the value is the same at `p` and `-p`
  have opp : ∀ p ∈ E, p ≠ 0 → ∀ s : ℝ, ‖s • w + ‖p‖⁻¹ • p‖ ≤ ‖s • w - ‖p‖⁻¹ • p‖ := by
    intro p hp hp0 s
    have hsw : ∀ a ∈ E, Perp (s • w) a := fun a ha => (hwE a ha).smul_left s
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∉ Submodule.span ℝ {w, p} := by
      by_contra hc
      push Not at hc
      have htop : Submodule.span ℝ {w, p} = ⊤ := Submodule.eq_top_iff'.2 hc
      have h1 : Module.rank ℝ X ≤ 2 := by
        rw [← rank_top ℝ X, ← htop]
        refine (rank_span_le _).trans ?_
        exact_mod_cast (Cardinal.mk_insert_le (a := w) (s := {p})).trans
          (by rw [Cardinal.mk_singleton]; norm_num)
      have h2 : (3 : Cardinal) ≤ 2 := hdim.trans h1
      exact absurd h2 (by norm_num)
    set z := z₀ - (g z₀ / ‖w‖) • w with hz
    have hzE : z ∈ E := by
      rw [memE, hz, map_sub, map_smul, hgw, smul_eq_mul]; field_simp; ring
    have hwS : w ∈ Submodule.span ℝ {w, p} := Submodule.subset_span (by simp)
    have hpS : p ∈ Submodule.span ℝ {w, p} := Submodule.subset_span (by simp)
    have hzp : ∀ k : ℝ, z ≠ k • p := by
      intro k hk
      apply hz₀
      have : z₀ = k • p + (g z₀ / ‖w‖) • w := by rw [← hk, hz]; abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hpS) (Submodule.smul_mem _ _ hwS)
    have h1 := mono_step hadd E hsw hp (E.sub_mem hzE hp) (by
      intro t ht
      rcases eq_or_ne t 0 with rfl | h0
      · exact hp0 (by simpa using ht)
      · refine hzp (1 - t⁻¹) ?_
        have : z = (1 - t⁻¹) • p + t⁻¹ • (p + t • (z - p)) := by
          match_scalars <;> field_simp
          ring
        rw [ht, smul_zero, add_zero] at this
        exact this)
    have h2 := mono_step hadd E hsw hzE (E.sub_mem (E.neg_mem hp) hzE) (by
      intro t ht
      rcases eq_or_ne t 1 with rfl | h0
      · exact hp0 (by simpa using ht)
      · have h0' : 1 - t ≠ 0 := sub_ne_zero.2 h0.symm
        refine hzp ((1 - t)⁻¹ * t) ?_
        have : z = ((1 - t)⁻¹ * t) • p + (1 - t)⁻¹ • (z + t • (-p - z)) := by
          match_scalars <;> field_simp <;> ring
        rw [ht, smul_zero, add_zero] at this
        exact this)
    rw [add_sub_cancel] at h1 h2
    have h3 := h1.trans h2
    rwa [norm_neg, smul_neg, ← sub_eq_add_neg] at h3
  have opp' : ∀ p ∈ E, ∀ s : ℝ, ‖s • w + p‖ = ‖s • w - p‖ := by
    intro p hp s
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
    have h1 := opp p hp hp0 (s / ‖p‖)
    have h2 := opp (-p) (E.neg_mem hp) (neg_ne_zero.2 hp0) (s / ‖p‖)
    rw [norm_neg, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h2
    have h3 := le_antisymm h1 h2
    have e1 : s • w + p = ‖p‖ • ((s / ‖p‖) • w + ‖p‖⁻¹ • p) := by
      match_scalars <;> field_simp
    have e2 : s • w - p = ‖p‖ • ((s / ‖p‖) • w - ‖p‖⁻¹ • p) := by
      match_scalars <;> field_simp
    rw [e1, e2, norm_smul, norm_smul, h3]
  refine ⟨‖w‖⁻¹ • (g : X →ₗ[ℝ] ℝ), ?_, fun x => ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    change ‖w‖⁻¹ * g w = 1
    rw [hgw]; field_simp
  · have hfx : (‖w‖⁻¹ • (g : X →ₗ[ℝ] ℝ)) x = ‖w‖⁻¹ * g x := rfl
    rw [hfx]
    set c := ‖w‖⁻¹ * g x with hc
    have hpE : x - c • w ∈ E := by
      rw [memE, map_sub, map_smul, hgw, hc, smul_eq_mul]; field_simp; ring
    have := opp' _ hpE c
    rw [add_sub_cancel] at this
    rw [this, ← norm_neg]; congr 1; module

/-- The reflection in a given direction is unique. -/
lemma Refl.unique {w : X} {f g : X →ₗ[ℝ] ℝ} (hw : w ≠ 0) (hf : Refl w f) (hg : Refl w g) :
    f = g := by
  ext x
  set d := f x - g x with hd
  have step : ∀ y, ‖y + (2 * (f y - g y)) • w‖ = ‖y‖ := by
    intro y
    have h1 := hg.2 (y - (2 * f y) • w)
    rw [hf.2 y] at h1
    rw [← h1]; congr 1
    rw [map_sub, map_smul, hg.1]; module
  have it : ∀ n : ℕ, ‖x + (2 * (n * d)) • w‖ = ‖x‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := step (x + (2 * (n * d)) • w)
      rw [ih, map_add, map_add, map_smul, map_smul, hf.1, hg.1] at this
      rw [← this]; congr 1
      push_cast
      simp only [smul_eq_mul, mul_one, hd]
      module
  by_contra hne
  have hd0 : 0 < |d| := abs_pos.2 (sub_ne_zero.2 hne)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖x‖ / (2 * |d| * ‖w‖))
  rw [div_lt_iff₀ (by positivity)] at hn
  have h1 : ‖(2 * (n * d)) • w‖ ≤ ‖x + (2 * (n * d)) • w‖ + ‖x‖ := by
    calc _ = ‖(x + (2 * (n * d)) • w) - x‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  rw [it n, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two, Nat.abs_cast] at h1
  linarith

lemma Refl.smul {w : X} {f : X →ₗ[ℝ] ℝ} (h : Refl w f) {c : ℝ} (hc : c ≠ 0) :
    Refl (c • w) (c⁻¹ • f) := by
  constructor
  · simp [h.1, hc]
  · intro x
    rw [← h.2 x]; congr 2
    simp only [LinearMap.smul_apply, smul_eq_mul, smul_smul]
    congr 1; field_simp

/-- For unit vectors `u, v` the reflections satisfy `f v = g u`. -/
lemma Refl.symm_unit [StrictConvexSpace ℝ X] (hex : ∀ w : X, w ≠ 0 → ∃ f, Refl w f) {u v : X}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {f g : X →ₗ[ℝ] ℝ} (hf : Refl u f) (hg : Refl v g) :
    f v = g u := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  rcases eq_or_ne (u + v) 0 with h0 | h0
  · have h1 : v = -u := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
    have h2 : u = -v := by rw [h1, neg_neg]
    calc f v = -1 := by rw [h1, map_neg, hf.1]
      _ = g u := by rw [h2, map_neg, hg.1]
  obtain ⟨h, hh⟩ := hex _ h0
  set w := u + v with hw
  -- the coordinate of `u` in the direction `u + v` is `1/2`
  have hhalf : h u = 1 / 2 := by
    set α := h u with hα
    set q := u - α • w with hq
    have hq0 : h q = 0 := by rw [hq, map_sub, map_smul, hh.1, ← hα]; simp
    have even : ∀ s : ℝ, ‖(-s) • w + q‖ = ‖s • w + q‖ := by
      intro s
      rw [← hh.2 (s • w + q)]; congr 1
      rw [map_add, map_smul, hh.1, hq0]; simp only [smul_eq_mul]; module
    have h1 : ‖α • w + q‖ = 1 := by rw [hq, add_sub_cancel, hu]
    have h2 : ‖(1 - α) • w + q‖ = 1 := by
      have : (-(1 - α)) • w + q = -v := by rw [hq, hw]; module
      rw [← even, this, norm_neg, hv]
    have lt : ∀ s t : ℝ, |s| < t → ‖s • w + q‖ < ‖t • w + q‖ := by
      intro s t hst
      have ht : 0 < t := (abs_nonneg s).trans_lt hst
      have hne : (-t) • w + q ≠ t • w + q := by
        intro he
        have : (2 * t) • w = 0 := by
          rw [show (2 * t) • w = (t • w + q) - ((-t) • w + q) by module, he, sub_self]
        rcases smul_eq_zero.1 this with h | h
        · linarith
        · exact h0 h
      obtain ⟨h3, h4⟩ := abs_lt.1 hst
      have := norm_combo_lt_of_ne (even t).le le_rfl hne (a := (t - s) / (2 * t))
        (b := (t + s) / (2 * t)) (div_pos (by linarith) (by linarith))
        (div_pos (by linarith) (by linarith)) (by field_simp; ring)
      convert this using 2
      match_scalars <;> field_simp <;> ring
    have eq_abs : ∀ s t : ℝ, ‖s • w + q‖ = ‖t • w + q‖ → |t| ≤ |s| := by
      intro s t hst
      by_contra hc
      push Not at hc
      have h3 := lt s |t| hc
      rcases abs_choice t with h | h
      · rw [h] at h3; linarith
      · rw [h, even] at h3; linarith
    have h3 : |α| = |1 - α| :=
      le_antisymm (eq_abs _ _ (h2.trans h1.symm)) (eq_abs _ _ (h1.trans h2.symm))
    rcases abs_eq_abs.1 h3 with h | h <;> linarith
  -- the isometry that exchanges `u` and `v`
  let T : X →ₗ[ℝ] X := (2 : ℝ) • h.smulRight w - LinearMap.id
  have hT : ∀ x, T x = (2 * h x) • w - x := by
    intro x
    simp [T, smul_smul]
  have hTn : ∀ x, ‖T x‖ = ‖x‖ := by
    intro x; rw [hT, ← hh.2 x, ← norm_neg]; congr 1; abel
  have hTu : T u = v := by rw [hT, hhalf, hw]; module
  have hTv : T v = u := by
    have : h v = 1 / 2 := by
      have h1 := hh.1
      rw [hw, map_add, hhalf] at h1; linarith
    rw [hT, this, hw]; module
  have hTT : ∀ x, T (T x) = x := by
    intro x
    have : h (T x) = h x := by
      rw [hT, map_sub, map_smul, hh.1, smul_eq_mul]; ring
    rw [hT (T x), this, hT]; abel
  have hr : Refl v (f.comp T) := by
    constructor
    · rw [LinearMap.comp_apply, hTv, hf.1]
    · intro x
      rw [← hTn (x - _), map_sub, map_smul, hTv, LinearMap.comp_apply, hf.2, hTn]
  have := Refl.unique hv0 hr hg
  rw [← this, LinearMap.comp_apply, hTu]

/-- Reflections in all directions and strict convexity give an inner product. -/
lemma exists_bilin [StrictConvexSpace ℝ X] (hex : ∀ w : X, w ≠ 0 → ∃ f, Refl w f) :
    ∃ B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧ ∀ x, B x x = ‖x‖ ^ 2 := by
  classical
  choose! F hF using hex
  let b : X → X → ℝ := fun x y => ‖x‖ ^ 2 * F x y
  have hsymm : ∀ x y, b x y = b y x := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · simp [b]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [b]
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have := Refl.symm_unit (fun w hw => ⟨F w, hF w hw⟩)
      (u := ‖x‖⁻¹ • x) (v := ‖y‖⁻¹ • y) (by rw [norm_smul, norm_inv, norm_norm]; field_simp)
      (by rw [norm_smul, norm_inv, norm_norm]; field_simp)
      ((hF x hx).smul (inv_ne_zero hxn)) ((hF y hy).smul (inv_ne_zero hyn))
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, inv_inv] at this
    simp only [b]
    field_simp at this
    exact this
  refine ⟨LinearMap.mk₂ ℝ b ?_ ?_ ?_ ?_, ?_, ?_⟩
  · intro x y z; rw [hsymm, hsymm x, hsymm y]; simp only [b, map_add]; ring
  · intro c x y; rw [hsymm, hsymm x]; simp only [b, map_smul, smul_eq_mul]; ring
  · intro x y z; simp only [b, map_add]; ring
  · intro c x y; simp only [b, map_smul, smul_eq_mul]; ring
  · intro x y; simpa using hsymm x y
  · intro x
    rw [LinearMap.mk₂_apply]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [b]
    · simp only [b]; rw [(hF x hx).1, mul_one]

/-- Main theorem for the closed sets `S a` (Problem 1 of the source). -/
theorem PropM.isInner (h : PropM X) (hdim : 3 ≤ Module.rank ℝ X) : IsInner X := by
  have := h.strictConvexSpace
  exact exists_bilin fun w hw => exists_refl (fun _ _ _ => h.perp_add) hdim hw

theorem IsInner.parallelogram (h : IsInner X) (x y : X) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  obtain ⟨B, _, h2⟩ := h
  simp only [← h2, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

theorem IsInner.innerProductSpaceable (h : IsInner X) : InnerProductSpaceable X :=
  ⟨fun x y => by have := h.parallelogram x y; linarith⟩

/-- An inner product structure that extends the given normed space structure. -/
theorem IsInner.exists_innerProductSpace (h : IsInner X) :
    ∃ I : InnerProductSpace ℝ X, I.toNormedSpace = ‹NormedSpace ℝ X› := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨{ ‹NormedSpace ℝ X› with
    inner := fun x y => B x y
    norm_sq_eq_re_inner := fun x => by simp [h2]
    conj_inner_symm := fun x y => by simpa using h1 y x
    add_left := fun x y z => by simp
    smul_left := fun x y r => by simp }, rfl⟩

theorem IsInner.propC (h : IsInner X) : PropC X := by
  obtain ⟨B, h1, h2⟩ := h
  have key : ∀ a x : X, ‖x - a‖ ^ 2 = ‖x‖ ^ 2 - 2 * B x a + ‖a‖ ^ 2 := by
    intro a x
    rw [← h2, ← h2, ← h2]
    simp only [map_sub, LinearMap.sub_apply, h1 a x]; ring
  rintro a ha ⟨x, hx, y, hy, hxy⟩
  rw [mem_S] at hx hy
  rw [mem_M] at hxy
  have ha' : 0 < ‖a‖ ^ 2 := by have := norm_pos_iff.2 ha; positivity
  have e1 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have e2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have e3 : ‖x + y - a‖ ^ 2 = ‖x + y‖ ^ 2 := by rw [hxy]
  rw [key] at e1 e2 e3
  rw [map_add, LinearMap.add_apply] at e3
  linarith

theorem propM_iff_isInner (hdim : 3 ≤ Module.rank ℝ X) : PropM X ↔ IsInner X :=
  ⟨fun h => h.isInner hdim, fun h => h.propC.propA.propB.propM⟩

/-- Problem 2 of the source: (M) ⇔ (C) in every real normed space. -/
theorem propM_iff_propC : PropM X ↔ PropC X := by
  refine ⟨fun h => ?_, fun h => h.propA.propB.propM⟩
  rcases le_or_gt (Module.rank ℝ X) 2 with hd | hd
  · exact (propM_iff_propC_of_rank_le_two hd).1 h
  · refine (h.isInner ?_).propC
    have := Order.succ_le_of_lt hd
    rwa [show Order.succ (2 : Cardinal) = 3 by
      rw [← Nat.cast_ofNat, Cardinal.succ_natCast]; norm_num] at this

/-! ### Dimension at least 3: (M°) implies an inner product -/

/-- The norm grows from `x` in the direction `c` (an arrow in the paper). -/
def Inc (x c : X) : Prop := ∀ ε : ℝ, 0 < ε → ‖x‖ < ‖x + ε • c‖

/-- (M°) makes `Inc` additive. -/
lemma PropMOpen.inc_add (h : PropMOpen X) {x y c : X} (hx : Inc x c) (hy : Inc y c) :
    Inc (x + y) c := by
  have hc : c ≠ 0 := by rintro rfl; simpa using hx 1 one_pos
  have step : ∀ ε : ℝ, 0 < ε → ‖x + y + ε • c‖ < ‖x + y + (2 * ε) • c‖ := by
    intro ε hε
    have h1 : x + ε • c ∈ L (ε • c) := by rw [mem_L, add_sub_cancel_right]; exact hx ε hε
    have h2 : y + ε • c ∈ L (ε • c) := by rw [mem_L, add_sub_cancel_right]; exact hy ε hε
    have h3 := h _ (smul_ne_zero hε.ne' hc) _ h1 _ h2
    rw [mem_L] at h3
    rwa [show x + ε • c + (y + ε • c) - ε • c = x + y + ε • c by module,
      show x + ε • c + (y + ε • c) = x + y + (2 * ε) • c by module] at h3
  have weak : ∀ t : ℝ, 0 < t → ‖x + y‖ ≤ ‖x + y + t • c‖ := by
    intro t ht
    have hn : ∀ n : ℕ, ‖x + y + (t * (1 / 2) ^ n) • c‖ ≤ ‖x + y + t • c‖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        refine (step _ (by positivity)).le.trans (le_of_eq_of_le ?_ ih)
        rw [show 2 * (t * (1 / 2 : ℝ) ^ (n + 1)) = t * (1 / 2) ^ n by rw [pow_succ]; ring]
    have hlim : Tendsto (fun n : ℕ => ‖x + y + (t * (1 / 2 : ℝ) ^ n) • c‖) atTop
        (𝓝 ‖x + y + (t * 0) • c‖) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      exact (((this.const_mul t).smul_const c).const_add (x + y)).norm
    have := le_of_tendsto' hlim hn
    simpa using this
  intro ε hε
  have h1 := step (ε / 2) (by linarith)
  rw [show 2 * (ε / 2) = ε by ring] at h1
  exact (weak (ε / 2) (by linarith)).trans_lt h1

/-- In dimension at least 3, (M°) implies strict convexity. -/
theorem PropMOpen.strictConvexSpace (h : PropMOpen X) (hdim : 3 ≤ Module.rank ℝ X) :
    StrictConvexSpace ℝ X := by
  refine StrictConvexSpace.of_norm_add_ne_two fun u v hu hv huv he => ?_
  -- a supporting functional `g` of the segment from `u` to `v`
  obtain ⟨g, hg1, hguv⟩ := exists_dual_vector ℝ (u + v) (by rw [he]; norm_num)
  have hguv : g u + g v = 2 := by rw [← map_add, hguv, he]; norm_num
  have gle : ∀ x, g x ≤ ‖x‖ := fun x =>
    (Real.le_norm_self _).trans ((g.le_opNorm x).trans_eq (by rw [hg1, one_mul]))
  have hgu : g u = 1 := by linarith [gle u, gle v]
  have hgv : g v = 1 := by linarith [gle u, gle v]
  set d := v - u with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 huv.symm
  have hgd : g d = 0 := by rw [hd, map_sub, hgu, hgv, sub_self]
  -- a second direction `e` in the kernel of `g`
  obtain ⟨e, hge, hed⟩ : ∃ e, g e = 0 ∧ ∀ k : ℝ, k • d ≠ e := by
    obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∉ Submodule.span ℝ {u, d} := by
      by_contra hc
      push Not at hc
      have htop : Submodule.span ℝ {u, d} = ⊤ := Submodule.eq_top_iff'.2 hc
      have h1 : Module.rank ℝ X ≤ 2 := by
        rw [← rank_top ℝ X, ← htop]
        refine (rank_span_le _).trans ?_
        exact_mod_cast (Cardinal.mk_insert_le (a := u) (s := {d})).trans
          (by rw [Cardinal.mk_singleton]; norm_num)
      have h2 : (3 : Cardinal) ≤ 2 := hdim.trans h1
      exact absurd h2 (by norm_num)
    refine ⟨z₀ - g z₀ • u, by simp [hgu], fun k hk => hz₀ ?_⟩
    have : z₀ = k • d + g z₀ • u := by rw [hk]; abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hli : LinearIndependent ℝ ![d, e] := (LinearIndependent.pair_iff' hd0).2 hed
  -- coordinates in the plane `u + span (d, e)`
  let ℓ : ℝ × ℝ →ₗ[ℝ] X :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight d + (LinearMap.snd ℝ ℝ ℝ).smulRight e
  have hℓ : ∀ s t : ℝ, ℓ (s, t) = s • d + t • e := fun s t => by simp [ℓ]
  have hℓ0 : ∀ z, ℓ z = 0 → z = 0 := by
    rintro ⟨s, t⟩ hz
    rw [hℓ] at hz
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli s t hz
    rw [h1, h2]; rfl
  have hgℓ : ∀ z, g (ℓ z) = 0 := by rintro ⟨s, t⟩; rw [hℓ]; simp [hgd, hge]
  -- the face
  set G : Set (ℝ × ℝ) := {z | ‖u + ℓ z‖ ≤ 1} with hG
  have hℓc : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  have hGcomp : IsCompact G := by
    obtain ⟨K, _, hK⟩ := ℓ.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 hℓ0)
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hcn : Continuous fun z : ℝ × ℝ => ‖u + ℓ z‖ := (continuous_const.add hℓc).norm
      exact isClosed_le hcn continuous_const
    · refine (hK.isBounded_preimage (Metric.isBounded_closedBall (x := (0 : X)) (r := 2))).subset ?_
      intro z hz
      have hz : ‖u + ℓ z‖ ≤ 1 := hz
      rw [mem_preimage, mem_closedBall_zero_iff]
      calc ‖ℓ z‖ = ‖(u + ℓ z) - u‖ := by congr 1; abel
        _ ≤ ‖u + ℓ z‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
  have one_le : ∀ z, 1 ≤ ‖u + ℓ z‖ := fun z => by
    have := gle (u + ℓ z); rwa [map_add, hgu, hgℓ, add_zero] at this
  have memG : ∀ z ∈ G, ‖u + ℓ z‖ = 1 := fun z hz => le_antisymm hz (one_le z)
  have h0G : (0 : ℝ × ℝ) ∈ G := by simp [hG, hu]
  have h1G : ((1, 0) : ℝ × ℝ) ∈ G := by
    simp only [hG, mem_ofPred_eq, hℓ]; simp [hd, hv]
  -- leaving the face strictly increases the norm
  have incG : ∀ z ∈ G, ∀ c, (∀ ε : ℝ, ε ≠ 0 → z + ε • c ∉ G) → Inc (u + ℓ z) (ℓ c) := by
    intro z hz c hc ε hε
    have := hc ε hε.ne'
    simp only [hG, mem_ofPred_eq, not_le] at this
    rw [memG z hz, add_assoc, ← map_smul, ← map_add]; exact this
  -- two points `p, q` of the face with the largest Euclidean distance
  have hcont : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      (z.1.1 - z.2.1) ^ 2 + (z.1.2 - z.2.2) ^ 2 := by fun_prop
  obtain ⟨⟨p, q⟩, ⟨hpG, hqG⟩, hmax⟩ :=
    (hGcomp.prod hGcomp).exists_isMaxOn ⟨(0, 0), h0G, h0G⟩ hcont.continuousOn
  have hmax : ∀ y ∈ G, ∀ z ∈ G,
      (y.1 - z.1) ^ 2 + (y.2 - z.2) ^ 2 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 :=
    fun y hy z hz => hmax (show (y, z) ∈ G ×ˢ G from ⟨hy, hz⟩)
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at hmax
  have hD : 0 < (p1 - q1) ^ 2 + (p2 - q2) ^ 2 := by
    have := hmax _ h1G _ h0G
    norm_num at this; linarith
  set D := (p1 - q1) ^ 2 + (p2 - q2) ^ 2 with hDdef
  set c : ℝ × ℝ := (p2 - q2, q1 - p1) with hc
  have hpc : ∀ ε : ℝ, ε ≠ 0 → ((p1, p2) : ℝ × ℝ) + ε • c ∉ G := by
    intro ε hε hmem
    have h1 := hmax _ hmem _ hqG
    simp only [hc, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1
    have h2 : 0 < ε ^ 2 * D := by positivity
    rw [hDdef] at h2; nlinarith
  have hqc : ∀ ε : ℝ, ε ≠ 0 → ((q1, q2) : ℝ × ℝ) + ε • c ∉ G := by
    intro ε hε hmem
    have h1 := hmax _ hmem _ hpG
    simp only [hc, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1
    have h2 : 0 < ε ^ 2 * D := by positivity
    rw [hDdef] at h2; nlinarith
  -- the face is contained in the line through `p` and `q`
  have line : ∀ r ∈ G, (r.1 - p1) * (p2 - q2) + (r.2 - p2) * (q1 - p1) = 0 := by
    rintro ⟨r1, r2⟩ hr
    simp only
    by_contra hne
    set μ := ((r1 - p1) * (p2 - q2) + (r2 - p2) * (q1 - p1)) / D with hμ
    have hμ0 : μ ≠ 0 := div_ne_zero hne hD.ne'
    set κ := ((r1 - p1) * (q1 - p1) + (r2 - p2) * (q2 - p2)) / D with hκ
    have e1 : r1 = p1 + κ * (q1 - p1) + μ * (p2 - q2) := by
      rw [hκ, hμ]; field_simp; rw [hDdef]; ring
    have e2 : r2 = p2 + κ * (q2 - p2) + μ * (q1 - p1) := by
      rw [hκ, hμ]; field_simp; rw [hDdef]; ring
    have h1 := hmax _ hr _ hpG
    have h2 := hmax _ hr _ hqG
    simp only at h1 h2
    have h1' : (κ ^ 2 + μ ^ 2) * D ≤ 1 * D := by
      calc _ = (r1 - p1) ^ 2 + (r2 - p2) ^ 2 := by rw [e1, e2, hDdef]; ring
        _ ≤ _ := by linarith
    have h2' : ((1 - κ) ^ 2 + μ ^ 2) * D ≤ 1 * D := by
      calc _ = (r1 - q1) ^ 2 + (r2 - q2) ^ 2 := by rw [e1, e2, hDdef]; ring
        _ ≤ _ := by linarith
    have h1'' := le_of_mul_le_mul_right h1' hD
    have h2'' := le_of_mul_le_mul_right h2' hD
    have hκ0 : 0 ≤ κ := by nlinarith [sq_nonneg μ]
    have hκ1 : κ ≤ 1 := by nlinarith [sq_nonneg μ]
    -- `p + q + μ c = r + (κ p + (1 - κ) q)`, so it has norm at most `2`
    have hsum : (u + ℓ (p1, p2)) + (u + ℓ (q1, q2)) + μ • ℓ c
        = (u + ℓ (r1, r2)) + (κ • (u + ℓ (p1, p2)) + (1 - κ) • (u + ℓ (q1, q2))) := by
      rw [e1, e2, hc]; simp only [hℓ]; module
    have hle : ‖(u + ℓ (p1, p2)) + (u + ℓ (q1, q2)) + μ • ℓ c‖ ≤ 2 := by
      rw [hsum]
      refine (norm_add_le _ _).trans ?_
      have := norm_combo_le (memG _ hpG).le (memG _ hqG).le hκ0 (sub_nonneg.2 hκ1) (by ring)
      linarith [memG _ hr]
    have hge : 2 ≤ ‖(u + ℓ (p1, p2)) + (u + ℓ (q1, q2))‖ := by
      have := gle ((u + ℓ (p1, p2)) + (u + ℓ (q1, q2)))
      simp only [map_add, hgu, hgℓ] at this
      linarith
    rcases hμ0.lt_or_gt with hneg | hpos
    · have h3 := h.inc_add
        (incG _ hpG (-c) fun ε hε => by
          rw [smul_neg, ← neg_smul]; exact hpc _ (neg_ne_zero.2 hε))
        (incG _ hqG (-c) fun ε hε => by
          rw [smul_neg, ← neg_smul]; exact hqc _ (neg_ne_zero.2 hε)) (-μ) (by linarith)
      rw [map_neg, smul_neg, neg_smul, neg_neg] at h3
      linarith
    · have h3 := h.inc_add (incG _ hpG c hpc) (incG _ hqG c hqc) μ hpos
      linarith
  -- `q - p` would be orthogonal to directions close to itself
  have hc0 : ℓ c ≠ 0 := by
    intro h0
    have := hℓ0 _ h0
    rw [hc, Prod.mk_eq_zero] at this
    rw [hDdef, this.1, show p1 - q1 = -(q1 - p1) by ring, this.2] at hD
    norm_num at hD
  set a : ℝ × ℝ := (q1 - p1, q2 - p2) with ha
  have ha0 : 0 < ‖ℓ a‖ := by
    rw [norm_pos_iff]
    intro h0
    have := hℓ0 _ h0
    rw [ha, Prod.mk_eq_zero] at this
    rw [hDdef, show p1 - q1 = -(q1 - p1) by ring, show p2 - q2 = -(q2 - p2) by ring,
      this.1, this.2] at hD
    norm_num at hD
  have hcpos : 0 < ‖ℓ c‖ := norm_pos_iff.2 hc0
  set η := ‖ℓ a‖ / ‖ℓ c‖ with hη
  have hη0 : 0 < η := by positivity
  -- the direction `b = a + η c`
  have hout : ∀ z : ℝ × ℝ, (z.1 - p1) * (p2 - q2) + (z.2 - p2) * (q1 - p1) = 0 →
      ∀ ε : ℝ, ε ≠ 0 → z + ε • (a + η • c) ∉ G := by
    rintro ⟨z1, z2⟩ hz ε hε hmem
    have h1 := line _ hmem
    simp only [ha, hc, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 hz
    have h2 : ε * η * D = 0 := by rw [hDdef]; linear_combination h1 - hz
    exact mul_ne_zero (mul_ne_zero hε hη0.ne') hD.ne' h2
  have hp' : Inc (u + ℓ (p1, p2)) (ℓ (a + η • c)) := incG _ hpG _ (hout _ (by simp))
  have hq' : Inc (-(u + ℓ (q1, q2))) (ℓ (a + η • c)) := by
    intro ε hε
    have := incG _ hqG (-(a + η • c)) (fun δ hδ => by
      rw [smul_neg, ← neg_smul]
      exact hout _ (by simp only; ring) _ (neg_ne_zero.2 hδ)) ε hε
    rw [norm_neg]
    refine this.trans_eq ?_
    rw [← norm_neg]; congr 1; rw [map_neg]; module
  have hfin := h.inc_add hp' hq' 1 one_pos
  have e3 : (u + ℓ (p1, p2)) + -(u + ℓ (q1, q2)) = -ℓ a := by
    rw [ha]; simp only [hℓ]; module
  rw [e3, map_add, map_smul, one_smul, neg_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hη0.le, hη, div_mul_cancel₀ _ hcpos.ne'] at hfin
  exact lt_irrefl _ hfin

/-- In a strictly convex space (M°) makes orthogonality additive on the left. -/
lemma PropMOpen.perp_add [StrictConvexSpace ℝ X] (h : PropMOpen X) {x y a : X}
    (hx : Perp x a) (hy : Perp y a) : Perp (x + y) a := by
  rcases eq_or_ne a 0 with rfl | ha
  · intro t; simp
  have inc : ∀ z : X, Perp z a → ∀ t : ℝ, t ≠ 0 → Inc z (t • a) := by
    intro z hz t ht ε hε
    rw [smul_smul]
    refine lt_of_le_of_ne (hz _) fun he => ?_
    have hne : z ≠ z + (ε * t) • a := fun h' =>
      smul_ne_zero (mul_ne_zero hε.ne' ht) ha (by simpa using h'.symm)
    have h1 := norm_combo_lt_of_ne (le_refl ‖z‖) he.ge hne (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (z + (ε * t) • a) = z + (ε * t / 2) • a by
      module] at h1
    exact absurd (hz _) (not_le.2 h1)
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have := h.inc_add (inc x hx t ht) (inc y hy t ht) 1 one_pos
    rw [one_smul] at this
    exact this.le

/-- In a strictly convex space (M°) implies (M). -/
theorem PropMOpen.propM [StrictConvexSpace ℝ X] (h : PropMOpen X) : PropM X := by
  intro a ha x hx y hy
  rw [mem_S]
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖x + y + (2 * ε) • a - a‖ ≤ ‖x + y + (2 * ε) • a‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have := h a ha _ (S_up_strict ha hx hε) _ (S_up_strict ha hy hε)
    rw [show x + ε • a + (y + ε • a) = x + y + (2 * ε) • a by module, mem_L] at this
    exact this.le
  have l1 : Tendsto (fun ε : ℝ => ‖x + y + (2 * ε) • a - a‖) (𝓝[>] 0)
      (𝓝 ‖x + y + ((2 : ℝ) * 0) • a - a‖) :=
    (Continuous.tendsto (f := fun ε : ℝ => ‖x + y + (2 * ε) • a - a‖) (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have l2 : Tendsto (fun ε : ℝ => ‖x + y + (2 * ε) • a‖) (𝓝[>] 0)
      (𝓝 ‖x + y + ((2 : ℝ) * 0) • a‖) :=
    (Continuous.tendsto (f := fun ε : ℝ => ‖x + y + (2 * ε) • a‖) (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  simpa using le_of_tendsto_of_tendsto l1 l2 h1

/-- Theorem 1 of the paper: in dimension at least 3, (M°) implies that the norm comes from an
inner product. -/
theorem PropMOpen.isInner (h : PropMOpen X) (hdim : 3 ≤ Module.rank ℝ X) : IsInner X := by
  have := h.strictConvexSpace hdim
  exact exists_bilin fun w hw => exists_refl (fun _ _ _ => h.perp_add) hdim hw

/-- Dimension at least 3: all the properties hold exactly for the inner product norms. -/
theorem tfae_of_three_le_rank (hdim : 3 ≤ Module.rank ℝ X) :
    List.TFAE [PropMOpen X, PropM X, PropM0 X, PropA X, PropB X, PropC X, IsInner X] := by
  tfae_have 1 → 7 := fun h => h.isInner hdim
  tfae_have 7 → 6 := IsInner.propC
  tfae_have 6 → 4 := PropC.propA
  tfae_have 4 → 5 := PropA.propB
  tfae_have 5 → 2 := PropB.propM
  tfae_have 2 ↔ 3 := propM_iff_propM0
  tfae_have 2 → 1 := PropM.propMOpen
  tfae_finish

/-- Every real normed space: (M), (M0), (A), (B) and (C) are equivalent. -/
theorem tfae_all : List.TFAE [PropM X, PropM0 X, PropA X, PropB X, PropC X] := by
  tfae_have 1 ↔ 2 := propM_iff_propM0
  tfae_have 1 ↔ 5 := propM_iff_propC
  tfae_have 5 → 3 := PropC.propA
  tfae_have 3 → 4 := PropA.propB
  tfae_have 4 → 1 := PropB.propM
  tfae_finish

/-! ### The theorems with the numbering of the paper -/

/-- In dimension at most 1 every norm is strictly convex. -/
lemma strictConvexSpace_of_rank_le_one (hdim : Module.rank ℝ X ≤ 1) : StrictConvexSpace ℝ X := by
  refine StrictConvexSpace.of_norm_add_ne_two fun u v hu hv huv he => ?_
  obtain ⟨w, hw⟩ := rank_le_one_iff.1 hdim
  obtain ⟨s, rfl⟩ := hw u
  obtain ⟨t, rfl⟩ := hw v
  rw [norm_smul] at hu hv
  rw [← add_smul, norm_smul] at he
  have hwn : ‖w‖ ≠ 0 := by intro h; rw [h, mul_zero] at hu; exact zero_ne_one hu
  have h1 : ‖s‖ = ‖t‖ := mul_right_cancel₀ hwn (hu.trans hv.symm)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  rcases abs_eq_abs.1 h1 with h | h
  · exact huv (by rw [h])
  · rw [h, neg_add_cancel, norm_zero, zero_mul] at he; norm_num at he

theorem theorem1 : Theorem1 := fun _ _ _ hdim h => h.isInner hdim

theorem theorem2 : Theorem2 := by
  intro X _ _
  refine ⟨?_, fun hd => ?_, fun hd => ?_, propM_iff_isInner⟩
  · tfae_have 1 → 2 := PropA.propB
    tfae_have 2 → 4 := PropB.propM
    tfae_have 4 ↔ 3 := propM_iff_propC
    tfae_have 3 → 1 := PropC.propA
    tfae_have 4 ↔ 5 := propM_iff_propM0
    tfae_finish
  · have h2 : Module.rank ℝ X ≤ 2 := hd.trans (by norm_num)
    exact (propM_iff_strictConvexSpace_of_rank_le_two h2).2 (strictConvexSpace_of_rank_le_one hd)
  · exact propM_iff_strictConvexSpace_of_rank_le_two hd.le

theorem problem1 : Problem1 := fun _ _ _ hdim h => h.isInner hdim
theorem problem2 : Problem2 := fun _ _ _ => propM_iff_propC
theorem problem3 : Problem3 := fun _ _ _ => propM_iff_propM0.2

#print axioms theorem1
#print axioms theorem2
#print axioms problem1
#print axioms problem2
#print axioms problem3
#print axioms not_propMOpen_max
#print axioms not_propMOpen_l1
#print axioms PropMOpen.strictConvexSpace
#print axioms PropM.strictConvexSpace
#print axioms PropM.propMOpen
#print axioms propC_of_finrank_eq_two
#print axioms IsInner.exists_innerProductSpace
#print axioms IsInner.innerProductSpaceable

end BisectorSemigroup
