import Mathlib

/-!
# Perpendiculars to the facets of a polytope

E. O. Buchman and F. A. Valentine (Any new Helly numbers?, Amer. Math. Monthly 89 (1982), 370-375) conjectured, as we
read the review in zbMATH: if a convex polytope `P` in `ℝⁿ` has at most `n + 2` facets, and if for every `n` facets some
point of `P` has perpendiculars to all of them, then some point of `P` has perpendiculars to all facets.

* `BuchmanValentine n`: this statement in dimension `n`.
* `not_buchmanValentine`: it is false for every `n ≥ 3`.
* `buchmanValentine_theorem_one`: with `n + 1` in place of `n` it is true, for any number of facets. This is Theorem 1
  of the paper. It is here as a test of the definitions.

Plan. `Bad u b k` collects properties of a list of `m` half-spaces `⟪u i, x⟫ + b i ≥ 0`. `not_BV`: `n + 2` such
half-spaces give a counterexample in `ℝⁿ`. `bad_three`: five half-spaces in `ℝ³`. `tower`: from dimension `n` to `n + 1`.
-/

open Set Finset Bornology Module
open scoped RealInnerProductSpace

namespace Perpendiculars

/-- The space `ℝⁿ` with the usual distance. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A perpendicular can be drawn from `x` to `F`: some point `y` of `F` itself is its foot, that is, `x - y` is orthogonal
to all directions in `F`. -/
def HasFoot {n : ℕ} (x : E n) (F : Set (E n)) : Prop :=
  ∃ y ∈ F, ∀ z ∈ F, ⟪x - y, z - y⟫ = 0

/-- A convex polytope with interior points: a bounded intersection of finitely many closed half-spaces. -/
def IsPolytope {n : ℕ} (P : Set (E n)) : Prop :=
  IsBounded P ∧ (interior P).Nonempty ∧
    ∃ H : Finset (E n × ℝ), P = {x | ∀ h ∈ H, 0 ≤ ⟪h.1, x⟫ + h.2}

/-- The facets: the nonempty exposed faces of dimension `n - 1`. -/
def facets {n : ℕ} (P : Set (E n)) : Set (Set (E n)) :=
  {F | F.Nonempty ∧ IsExposed ℝ P F ∧ finrank ℝ (vectorSpan ℝ F) + 1 = n}

/-- The conjecture in dimension `n`. -/
def BuchmanValentine (n : ℕ) : Prop :=
  ∀ P : Set (E n), IsPolytope P → (facets P).encard ≤ n + 2 →
    (∀ A ⊆ facets P, A.encard = n → ∃ x ∈ P, ∀ F ∈ A, HasFoot x F) →
    ∃ x ∈ P, ∀ F ∈ facets P, HasFoot x F

/-! ## Data -/

variable {n m : ℕ}

/-- The value of inequality `i` at `x`. -/
noncomputable def d (u : Fin m → E n) (b : Fin m → ℝ) (i : Fin m) (x : E n) : ℝ := ⟪u i, x⟫ + b i

/-- `L u b i j x ≥ 0` says: the foot of `x` on plane `i` satisfies inequality `j`. -/
noncomputable def L (u : Fin m → E n) (b : Fin m → ℝ) (i j : Fin m) (x : E n) : ℝ :=
  ‖u i‖ ^ 2 * d u b j x - ⟪u i, u j⟫ * d u b i x

/-- `m` half-spaces with a positive relation between the normals, bounded for all offsets, with normals in different
directions. All but two arbitrary facets have a common good point, in a strict sense. No point is good for all. -/
structure Bad (u : Fin m → E n) (b k : Fin m → ℝ) : Prop where
  pos : ∀ i, 0 < k i
  rel : ∑ i, k i • u i = 0
  bdd : ∀ c : Fin m → ℝ, IsBounded {x | ∀ i, 0 ≤ d u c i x}
  ang : ∀ i j, i ≠ j → ⟪u i, u j⟫ < ‖u i‖ * ‖u j‖
  good : ∀ p q, p ≠ q → ∃ x, (∀ i, 0 < d u b i x) ∧ ∀ i, i ≠ p → i ≠ q → ∀ j, j ≠ i → 0 < L u b i j x
  bad : ∀ x, (∀ i, 0 ≤ d u b i x) → ∃ i j, L u b i j x < 0

lemma d_add (u : Fin m → E n) (b : Fin m → ℝ) (i : Fin m) (x v : E n) :
    d u b i (x + v) = d u b i x + ⟪u i, v⟫ := by simp only [d, inner_add_right]; ring

lemma continuous_d (u : Fin m → E n) (b : Fin m → ℝ) (i : Fin m) : Continuous (d u b i) := by
  unfold d; fun_prop

/-- Small steps in any direction do not leave the open solid. -/
lemma step (u : Fin m → E n) (b : Fin m → ℝ) (s : Finset (Fin m)) {x : E n}
    (hx : ∀ i ∈ s, 0 < d u b i x) (v : E n) : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, 0 < d u b i (x + t • v) := by
  have h : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), ∀ i ∈ s, 0 < d u b i (x + t • v) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hc : Continuous fun t : ℝ => d u b i (x + t • v) := by unfold d; fun_prop
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (hx i hi))
  obtain ⟨t, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h1⟩

/-! ## From the data to the solid -/

section solid
variable {u : Fin m → E n} {b k : Fin m → ℝ}

/-- The solid. -/
def P (u : Fin m → E n) (b : Fin m → ℝ) : Set (E n) := {x | ∀ i, 0 ≤ d u b i x}
/-- Its facet number `i`. -/
def Fc (u : Fin m → E n) (b : Fin m → ℝ) (i : Fin m) : Set (E n) := {x ∈ P u b | d u b i x = 0}

lemma convex_P : Convex ℝ (P u b) := by
  intro x hx y hy s t hs ht hst i
  have : d u b i (s • x + t • y) = s * d u b i x + t * d u b i y := by
    simp only [d, inner_add_right, inner_smul_right]
    linear_combination (-(b i)) * hst
  rw [this]; exact add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i))

lemma Bad.ne_zero (h : Bad u b k) (hm : 2 ≤ m) (i : Fin m) : u i ≠ 0 := by
  intro h0
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  obtain ⟨j, hj⟩ := exists_ne i
  have := h.ang i j hj.symm
  simp [h0] at this

/-- The foot on plane `i`. -/
lemma foot_mem (hu : ∀ i, u i ≠ 0) {i : Fin m} {x : E n} (hx : ∀ j, j ≠ i → 0 < L u b i j x) :
    d u b i (x + (-(d u b i x / ‖u i‖ ^ 2)) • u i) = 0 ∧
    ∀ j, j ≠ i → 0 < d u b j (x + (-(d u b i x / ‖u i‖ ^ 2)) • u i) := by
  have hn : 0 < ‖u i‖ ^ 2 := by have := norm_pos_iff.2 (hu i); positivity
  constructor
  · rw [d_add, inner_smul_right, real_inner_self_eq_norm_sq, neg_mul, div_mul_cancel₀ _ hn.ne', add_neg_cancel]
  · intro j hj
    have h := hx j hj
    have : d u b j (x + (-(d u b i x / ‖u i‖ ^ 2)) • u i) = L u b i j x / ‖u i‖ ^ 2 := by
      rw [d_add, inner_smul_right, L, real_inner_comm (u i) (u j), sub_div, mul_div_cancel_left₀ _ hn.ne']; ring
    rw [this]; positivity

lemma Bad.face (h : Bad u b k) (hm : 3 ≤ m) (i : Fin m) :
    ∃ x, d u b i x = 0 ∧ ∀ j, j ≠ i → 0 < d u b j x := by
  have hc : 1 < ({i}ᶜ : Finset (Fin m)).card := by rw [card_compl, Fintype.card_fin, Finset.card_singleton]; omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hc
  simp only [Finset.mem_compl, Finset.mem_singleton] at hp hq
  obtain ⟨x, _, hx⟩ := h.good p q hpq
  exact ⟨_, foot_mem (h.ne_zero (by omega)) (hx i (Ne.symm hp) (Ne.symm hq))⟩

lemma hasFoot_of_L (hu : ∀ i, u i ≠ 0) {i : Fin m} {x : E n} (hx : ∀ j, j ≠ i → 0 < L u b i j x) :
    HasFoot x (Fc u b i) := by
  obtain ⟨h1, h2⟩ := foot_mem hu hx
  refine ⟨_, ⟨fun j => ?_, h1⟩, fun z hz => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · exact h1.ge
    · exact (h2 j hj).le
  · have h3 := hz.2
    set y := x + (-(d u b i x / ‖u i‖ ^ 2)) • u i with hy
    have h4 : ⟪u i, z - y⟫ = 0 := by
      rw [inner_sub_right]; unfold d at h1 h3; linarith
    have h5 : x - y = (d u b i x / ‖u i‖ ^ 2) • u i := by rw [hy, neg_smul]; abel
    rw [h5, inner_smul_left, h4, mul_zero]

lemma mem_face_step {i : Fin m} {y v : E n} (h0 : d u b i y = 0) (h1 : ∀ j, j ≠ i → 0 < d u b j y)
    (hv : ⟪u i, v⟫ = 0) : ∃ t : ℝ, 0 < t ∧ y + t • v ∈ Fc u b i := by
  obtain ⟨t, ht, h2⟩ := step u b {i}ᶜ (x := y) (fun j hj => h1 j (by simpa using hj)) v
  have h3 : d u b i (y + t • v) = 0 := by rw [d_add, h0, inner_smul_right, hv]; ring
  refine ⟨t, ht, fun j => ?_, h3⟩
  rcases eq_or_ne j i with rfl | hj
  · exact h3.ge
  · exact (h2 j (by simpa using hj)).le

lemma face_mem {i : Fin m} {y : E n} (h0 : d u b i y = 0) (h1 : ∀ j, j ≠ i → 0 < d u b j y) :
    y ∈ Fc u b i := by
  refine ⟨fun j => ?_, h0⟩
  rcases eq_or_ne j i with rfl | hj
  · exact h0.ge
  · exact (h1 j hj).le

lemma L_of_hasFoot (hu : ∀ i, u i ≠ 0) {i : Fin m} {y0 : E n} (h0 : d u b i y0 = 0)
    (h1 : ∀ j, j ≠ i → 0 < d u b j y0) {x : E n} (hx : HasFoot x (Fc u b i)) (j : Fin m) :
    0 ≤ L u b i j x := by
  obtain ⟨y, hy, hz⟩ := hx
  have hn : ‖u i‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 (hu i); positivity
  set c := ⟪u i, x - y⟫ / ‖u i‖ ^ 2 with hc
  set v := x - y - c • u i with hv
  have hv0 : ⟪u i, v⟫ = 0 := by
    rw [hv, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hc, div_mul_cancel₀ _ hn, sub_self]
  obtain ⟨t, ht, h2⟩ := mem_face_step h0 h1 hv0
  have h3 := hz _ h2
  have h4 := hz _ (face_mem h0 h1)
  have h5 : ⟪x - y, v⟫ = 0 := by
    have : y0 + t • v - y = (y0 - y) + t • v := by abel
    rw [this, inner_add_right, h4, inner_smul_right, zero_add] at h3
    exact (mul_eq_zero.1 h3).resolve_left ht.ne'
  have h6 : ⟪v, v⟫ = 0 := by
    have : ⟪v, v⟫ = ⟪x - y, v⟫ - c * ⟪u i, v⟫ := by
      conv_lhs => rw [hv, inner_sub_left, inner_smul_left]
      rw [← hv]; simp
    rw [this, h5, hv0]; ring
  have h7 : x = y + c • u i := by
    have := inner_self_eq_zero.1 h6
    rw [hv, sub_eq_zero, sub_eq_iff_eq_add] at this
    rw [this]; abel
  have h8 : L u b i j x = ‖u i‖ ^ 2 * d u b j y := by
    rw [L, h7, d_add, d_add, hy.2, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (u i) (u j)]; ring
  rw [h8]; exact mul_nonneg (sq_nonneg _) (hy.1 j)

lemma vectorSpan_Fc {i : Fin m} {y0 : E n} (h0 : d u b i y0 = 0) (h1 : ∀ j, j ≠ i → 0 < d u b j y0) :
    vectorSpan ℝ (Fc u b i) = (ℝ ∙ u i)ᗮ := by
  apply le_antisymm
  · rw [vectorSpan, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have h2 := hx.2; have h3 := hy.2
    unfold d at h2 h3
    change ⟪u i, x - y⟫ = 0
    rw [inner_sub_right]; linarith
  · intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hv
    obtain ⟨t, ht, h2⟩ := mem_face_step h0 h1 hv
    have h3 := vsub_mem_vectorSpan ℝ h2 (face_mem h0 h1)
    rw [vsub_eq_sub, add_sub_cancel_left] at h3
    exact (Submodule.smul_mem_iff _ ht.ne').1 h3

lemma Fc_mem_facets (hu : ∀ i, u i ≠ 0) {i : Fin m} {y0 : E n} (h0 : d u b i y0 = 0)
    (h1 : ∀ j, j ≠ i → 0 < d u b j y0) (hn : 1 ≤ n) : Fc u b i ∈ facets (P u b) := by
  refine ⟨⟨y0, face_mem h0 h1⟩, fun _ => ⟨-(innerSL ℝ (u i)), ?_⟩, ?_⟩
  · ext x
    simp only [Fc, Set.mem_ofPred_eq, _root_.neg_apply, innerSL_apply_apply, neg_le_neg_iff]
    refine and_congr_right fun hx => ⟨fun h y hy => ?_, fun h => ?_⟩
    · have := hy i; unfold d at this h; linarith
    · have h2 := h y0 (face_mem h0 h1).1
      have h3 := hx i
      unfold d at *; linarith
  · rw [vectorSpan_Fc h0 h1]
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have : Fact (finrank ℝ (E (n + 1)) = n + 1) := ⟨by simp⟩
    rw [Submodule.finrank_orthogonal_span_singleton (n := n) (hu i)]

lemma facets_subset (hu : ∀ i, u i ≠ 0) (hm : 0 < m)
    (hf : ∀ i, ∃ x, d u b i x = 0 ∧ ∀ j, j ≠ i → 0 < d u b j x) :
    facets (P u b) ⊆ Set.range (Fc u b) := by
  rintro G ⟨hne, hexp, hrank⟩
  have hconv : Convex ℝ G := hexp.convex convex_P
  have hGP : G ⊆ P u b := hexp.subset
  obtain ⟨l, hl⟩ := hexp hne
  have key : ∃ i, G ⊆ Fc u b i := by
    by_contra hcon
    push Not at hcon
    have hp : ∀ i, ∃ p ∈ G, 0 < d u b i p := by
      intro i
      obtain ⟨p, hp, hp2⟩ := Set.not_subset.1 (hcon i)
      exact ⟨p, hp, lt_of_le_of_ne (hGP hp i) fun h => hp2 ⟨hGP hp, h.symm⟩⟩
    choose p hpG hpos using hp
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set q := ∑ i, (1 / (m : ℝ)) • p i with hq
    have hqG : q ∈ G := hconv.sum_mem (fun i _ => by positivity) (by simp [hm'.ne']) fun i _ => hpG i
    have hqd : ∀ i, 0 < d u b i q := by
      intro i
      have : d u b i q = ∑ j, (1 / (m : ℝ)) * d u b i (p j) := by
        simp only [d, hq, inner_sum, inner_smul_right, mul_add, sum_add_distrib, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [this]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (by positivity) (hGP (hpG j) i))
        ⟨i, Finset.mem_univ _, mul_pos (by positivity) (hpos i)⟩
    have hl0 : ∀ v, l v ≤ 0 := by
      intro v
      obtain ⟨t, ht, h⟩ := step u b Finset.univ (fun i _ => hqd i) v
      have h2 := hqG; rw [hl] at h2
      have h3 := h2.2 (q + t • v) fun i => (h i (Finset.mem_univ i)).le
      rw [map_add, map_smul, smul_eq_mul] at h3
      by_contra hv; push Not at hv
      nlinarith [mul_pos ht hv]
    have hl1 : ∀ v, l v = 0 := fun v => le_antisymm (hl0 v) (by have := hl0 (-v); rw [map_neg] at this; linarith)
    have hGe : ∀ x ∈ P u b, x ∈ G := fun x hx => by rw [hl]; exact ⟨hx, fun y _ => by rw [hl1, hl1]⟩
    have htop : vectorSpan ℝ G = ⊤ := by
      rw [eq_top_iff]; intro v _
      obtain ⟨t, ht, h⟩ := step u b Finset.univ (fun i _ => hqd i) v
      have h3 := vsub_mem_vectorSpan ℝ (hGe _ fun i => (h i (Finset.mem_univ i)).le) hqG
      rw [vsub_eq_sub, add_sub_cancel_left] at h3
      exact (Submodule.smul_mem_iff _ ht.ne').1 h3
    rw [htop, finrank_top] at hrank
    simp at hrank
  obtain ⟨i, hi⟩ := key
  refine ⟨i, Set.Subset.antisymm ?_ hi⟩
  obtain ⟨y0, h0, h1⟩ := hf i
  have hs : vectorSpan ℝ G = vectorSpan ℝ (Fc u b i) := by
    apply Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hi)
    have h2 := (Fc_mem_facets hu h0 h1 (by omega)).2.2
    omega
  intro z hz
  obtain ⟨g, hg⟩ := hne
  have h3 : z - g ∈ vectorSpan ℝ G := by rw [hs]; exact vsub_mem_vectorSpan ℝ hz (hi hg)
  have h4 : ∀ v ∈ vectorSpan ℝ G, l v = 0 := by
    intro v hv
    have : vectorSpan ℝ G ≤ LinearMap.ker (l : E n →ₗ[ℝ] ℝ) := by
      rw [vectorSpan, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [hl] at hx hy
      simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub]
      exact sub_eq_zero.2 (le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1))
    exact this hv
  have h5 := h4 _ h3
  rw [map_sub, sub_eq_zero] at h5
  rw [hl] at hg ⊢
  exact ⟨hz.1, fun y hy => h5 ▸ hg.2 y hy⟩

lemma isPolytope_P (h : Bad u b k) (hm : 2 ≤ m) : IsPolytope (P u b) := by
  classical
  refine ⟨h.bdd b, ?_, Finset.univ.image fun i => (u i, b i), ?_⟩
  · have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
    obtain ⟨p, q, hpq⟩ := exists_pair_ne (Fin m)
    obtain ⟨x, hx, _⟩ := h.good p q hpq
    refine ⟨x, mem_interior.2 ⟨⋂ i, {x | 0 < d u b i x}, fun y hy i => ?_, ?_, ?_⟩⟩
    · exact (Set.mem_iInter.1 hy i).le
    · exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_d u b i)
    · exact Set.mem_iInter.2 hx
  · ext x; simp [P, d]

/-- Such data with `m = n + 2` refute the conjecture in dimension `n`. -/
theorem not_BV {u : Fin (n + 2) → E n} {b k : Fin (n + 2) → ℝ} (hn : 1 ≤ n) (h : Bad u b k) :
    ¬ BuchmanValentine n := by
  classical
  intro H
  have hu := h.ne_zero (by omega)
  have hf := h.face (by omega)
  have hsub := facets_subset hu (by omega) hf
  obtain ⟨x, hx, hF⟩ := H (P u b) (isPolytope_P h (by omega))
    (by
      calc (facets (P u b)).encard ≤ (Set.range (Fc u b)).encard := Set.encard_le_encard hsub
        _ = (Fc u b '' Set.univ).encard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set (Fin (n + 2))).encard := Set.encard_image_le _ _
        _ = n + 2 := by rw [Set.encard_univ]; simp)
    (by
      intro A hA hcard
      choose! g hg using fun F (hF : F ∈ A) => hsub (hA hF)
      have hAf : A.Finite := Set.finite_of_encard_eq_coe hcard
      set J : Finset (Fin (n + 2)) := hAf.toFinset.image g with hJ
      have hJc : J.card ≤ n := by
        refine Finset.card_image_le.trans ?_
        rw [hAf.encard_eq_coe_toFinset_card] at hcard
        exact_mod_cast hcard.le
      have hc : 1 < (Jᶜ).card := by rw [Finset.card_compl, Fintype.card_fin]; omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hc
      obtain ⟨x, hx, hL⟩ := h.good p q hpq
      refine ⟨x, fun i => (hx i).le, fun F hF => ?_⟩
      have hgJ : g F ∈ J := Finset.mem_image_of_mem _ (hAf.mem_toFinset.2 hF)
      rw [← hg F hF]
      refine hasFoot_of_L hu (hL _ ?_ ?_)
      · rintro h; rw [h] at hgJ; exact Finset.mem_compl.1 hp hgJ
      · rintro h; rw [h] at hgJ; exact Finset.mem_compl.1 hq hgJ)
  obtain ⟨i, j, hij⟩ := h.bad x hx
  obtain ⟨y0, h0, h1⟩ := hf i
  exact absurd (L_of_hasFoot hu h0 h1 (hF _ (Fc_mem_facets hu h0 h1 hn)) j) (not_le.2 hij)

end solid
/-! ## The tower: from dimension `n` to dimension `n + 1` -/

section tower

/-- The point `(z, x)` of `ℝ × ℝⁿ = ℝⁿ⁺¹`. -/
noncomputable def ext (z : ℝ) (x : E n) : E (n + 1) := WithLp.toLp 2 (Fin.cons z x.ofLp)

lemma inner_ext (z w : ℝ) (x y : E n) : ⟪ext z x, ext w y⟫ = z * w + ⟪x, y⟫ := by
  simp only [ext, PiLp.inner_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, RCLike.inner_apply,
    conj_trivial]
  ring

lemma norm_ext (z : ℝ) (x : E n) : ‖ext z x‖ ^ 2 = z ^ 2 + ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ext, real_inner_self_eq_norm_sq]; ring

lemma ext_surj (p : E (n + 1)) : ∃ z x, p = ext z x := by
  refine ⟨p 0, WithLp.toLp 2 (Fin.tail p.ofLp), ?_⟩
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [ext]

lemma ext_sum {ι : Type*} (s : Finset ι) (z : ι → ℝ) (x : ι → E n) :
    ∑ i ∈ s, ext (z i) (x i) = ext (∑ i ∈ s, z i) (∑ i ∈ s, x i) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [ext]

lemma smul_ext (c z : ℝ) (x : E n) : c • ext z x = ext (c * z) (c • x) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [ext]

lemma ext_add (z w : ℝ) (x y : E n) : ext z x + ext w y = ext (z + w) (x + y) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [ext]

variable (u : Fin m → E n) (b k : Fin m → ℝ)

/-- The normals of the tower: the base, and the sides with a small slope. -/
noncomputable def up (e : ℝ) (g : Fin m → ℝ) : Fin (m + 1) → E (n + 1) :=
  Fin.cons (ext e 0) fun i => ext (e * g i) (u i)

/-- The base has offset `0`, the sides keep their offsets. -/
noncomputable def upb : Fin (m + 1) → ℝ := Fin.cons 0 b

variable {u b k}

/-- Value of side `i` at the point `x` in the height `t`. -/
noncomputable def D (u : Fin m → E n) (b g : Fin m → ℝ) (i : Fin m) (x : E n) (t : ℝ) : ℝ := ⟪u i, x⟫ + b i + g i * t

lemma d_side (e : ℝ) (g : Fin m → ℝ) (i : Fin m) (z : ℝ) (x : E n) :
    d (up u e g) (upb b) i.succ (ext z x) = D u b g i x (e * z) := by
  simp only [d, up, upb, Fin.cons_succ, inner_ext, D]; ring

lemma d_base (e : ℝ) (g : Fin m → ℝ) (z : ℝ) (x : E n) :
    d (up u e g) (upb b) 0 (ext z x) = e * z := by
  simp [d, up, upb, inner_ext]

lemma L_side_side (e : ℝ) (g : Fin m → ℝ) (i j : Fin m) (z : ℝ) (x : E n) :
    L (up u e g) (upb b) i.succ j.succ (ext z x) =
      (‖u i‖ ^ 2 * D u b g j x (e * z) - ⟪u i, u j⟫ * D u b g i x (e * z)) +
      e ^ 2 * (g i ^ 2 * D u b g j x (e * z) - g i * g j * D u b g i x (e * z)) := by
  rw [L, d_side, d_side]
  simp only [up, Fin.cons_succ, inner_ext, norm_ext]; ring

lemma L_side_base (e : ℝ) (g : Fin m → ℝ) (i : Fin m) (z : ℝ) (x : E n) :
    L (up u e g) (upb b) i.succ 0 (ext z x) =
      ‖u i‖ ^ 2 * (e * z) + e ^ 2 * (g i ^ 2 * (e * z) - g i * D u b g i x (e * z)) := by
  rw [L, d_side, d_base]
  simp only [up, Fin.cons_succ, Fin.cons_zero, inner_ext, norm_ext, inner_zero_right]; ring

lemma L_base_side (e : ℝ) (g : Fin m → ℝ) (j : Fin m) (z : ℝ) (x : E n) :
    L (up u e g) (upb b) 0 j.succ (ext z x) = e ^ 2 * d u b j x := by
  rw [L, d_side, d_base]
  simp only [up, Fin.cons_succ, Fin.cons_zero, inner_ext, norm_ext, inner_zero_left, norm_zero, D, d]; ring

lemma eventually_pos {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) :
    ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), 0 < f e :=
  ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h)

/-- A good point of the limit problem (`e = 0`) is good for all small `e > 0`. -/
lemma good_eventually (g : Fin m → ℝ) (I : Finset (Fin m)) (x : E n) (t : ℝ) (ht : 0 < t)
    (hu : ∀ i, u i ≠ 0) (h1 : ∀ i, 0 < D u b g i x t)
    (h2 : ∀ i ∈ I, ∀ j, j ≠ i → 0 < ‖u i‖ ^ 2 * D u b g j x t - ⟪u i, u j⟫ * D u b g i x t) :
    ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), (∀ i, 0 < d (up u e g) (upb b) i (ext (t / e) x)) ∧
      ∀ i ∈ I, ∀ j, j ≠ i.succ → 0 < L (up u e g) (upb b) i.succ j (ext (t / e) x) := by
  have a1 : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), ∀ i ∈ I, ∀ j, j ≠ i → 0 <
      (‖u i‖ ^ 2 * D u b g j x t - ⟪u i, u j⟫ * D u b g i x t) +
      e ^ 2 * (g i ^ 2 * D u b g j x t - g i * g j * D u b g i x t) := by
    rw [Filter.eventually_all_finset]; intro i hi
    rw [Filter.eventually_all]; intro j
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall fun e h => absurd hj h
    · filter_upwards [eventually_pos (f := fun e => (‖u i‖ ^ 2 * D u b g j x t - ⟪u i, u j⟫ * D u b g i x t) +
        e ^ 2 * (g i ^ 2 * D u b g j x t - g i * g j * D u b g i x t)) (by fun_prop)
        (by simpa using h2 i hi j hj)] with e he _ using he
  have a2 : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), ∀ i, 0 <
      ‖u i‖ ^ 2 * t + e ^ 2 * (g i ^ 2 * t - g i * D u b g i x t) := by
    rw [Filter.eventually_all]; intro i
    have := norm_pos_iff.2 (hu i)
    exact eventually_pos (f := fun e => ‖u i‖ ^ 2 * t + e ^ 2 * (g i ^ 2 * t - g i * D u b g i x t))
      (by fun_prop) (by simpa using by positivity)
  filter_upwards [a1, a2, self_mem_nhdsWithin] with e h3 h4 he
  have he' : (0 : ℝ) < e := he
  have h5 : e * (t / e) = t := mul_div_cancel₀ t he'.ne'
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [d_base, h5]; exact ht
    · rw [d_side, h5]; exact h1 i
  · intro i hi j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _; rw [L_side_base, h5]; exact h4 i
    · intro hj; rw [L_side_side, h5]; exact h3 i hi j fun h => hj (by rw [h])

/-- The step from dimension `n` to `n + 1`: one more facet. -/
theorem tower (h : Bad u b k) (hn : 1 ≤ n) (hm : 3 ≤ m) :
    ∃ (u' : Fin (m + 1) → E (n + 1)) (b' k' : Fin (m + 1) → ℝ), Bad u' b' k' := by
  classical
  have hu := h.ne_zero (by omega)
  have hun : ∀ i, 0 < ‖u i‖ := fun i => norm_pos_iff.2 (hu i)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hrel : ∀ x : E n, ∑ i, k i * ⟪u i, x⟫ = 0 := by
    intro x
    have := congrArg (fun v => ⟪v, x⟫) h.rel
    simpa [sum_inner, inner_smul_left] using this
  -- the offsets at the top: `r ‖u i‖`
  have hkb : 0 < ∑ i, k i * b i := by
    obtain ⟨p, q, hpq⟩ : ∃ p q : Fin m, p ≠ q := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
    obtain ⟨x, hx, _⟩ := h.good p q hpq
    have h1 : 0 < ∑ i, k i * d u b i x := Finset.sum_pos (fun i _ => mul_pos (h.pos i) (hx i)) hne
    simpa only [d, mul_add, Finset.sum_add_distrib, hrel, zero_add] using h1
  have hku : 0 < ∑ i, k i * ‖u i‖ := Finset.sum_pos (fun i _ => mul_pos (h.pos i) (hun i)) hne
  obtain ⟨r, hr, hrk⟩ : ∃ r : ℝ, 0 < r ∧ r * ∑ i, k i * ‖u i‖ < ∑ i, k i * b i := by
    refine ⟨(∑ i, k i * b i) / (2 * ∑ i, k i * ‖u i‖), by positivity, ?_⟩
    have : (∑ i, k i * b i) / (2 * ∑ i, k i * ‖u i‖) * ∑ i, k i * ‖u i‖ = (∑ i, k i * b i) / 2 := by
      field_simp
    rw [this]; linarith
  set a : Fin m → ℝ := fun i => r * ‖u i‖ - b i with ha
  have hka : ∑ i, k i * a i < 0 := by
    have : ∑ i, k i * a i = r * ∑ i, k i * ‖u i‖ - ∑ i, k i * b i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [ha]; ring
    rw [this]; linarith
  set A := -∑ i, k i * a i with hA
  have hA0 : 0 < A := by linarith
  set T := (∑ i, k i * b i) / A with hT
  -- the compact set of all pairs (point of a horizontal section, height)
  set K : Set (E n × ℝ) := {y | 0 ≤ y.2 ∧ ∀ i, 0 ≤ D u b a i y.1 y.2} with hK
  have hDc : ∀ i, Continuous fun y : E n × ℝ => D u b a i y.1 y.2 := by intro i; unfold D; fun_prop
  have hKT : ∀ y ∈ K, y.2 ≤ T := by
    intro y hy
    have h1 : 0 ≤ ∑ i, k i * D u b a i y.1 y.2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (h.pos i).le (hy.2 i)
    have h2 : ∑ i, k i * D u b a i y.1 y.2 = ∑ i, k i * b i - A * y.2 := by
      have : ∀ i, k i * D u b a i y.1 y.2 = k i * ⟪u i, y.1⟫ + k i * b i + k i * a i * y.2 := by
        intro i; unfold D; ring
      simp only [this, Finset.sum_add_distrib, hrel, ← Finset.sum_mul]; rw [hA]; ring
    rw [hT, le_div_iff₀ hA0]; linarith
  have hKcomp : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : K = {y | 0 ≤ y.2} ∩ ⋂ i, {y | 0 ≤ D u b a i y.1 y.2} := by ext y; simp [hK]
      rw [this]
      exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_iInter fun i => isClosed_le continuous_const (hDc i))
    · refine ((h.bdd fun i => b i + |a i| * T).prod (Metric.isBounded_Icc 0 T)).subset ?_
      intro y hy
      refine ⟨fun i => ?_, hy.1, hKT y hy⟩
      have h1 := hy.2 i
      have h2 : a i * y.2 ≤ |a i| * T :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) hy.1).trans
          (mul_le_mul_of_nonneg_left (hKT y hy) (abs_nonneg _))
      unfold D at h1; unfold d; linarith
  -- near the ground the sides have no good point: a positive lower bound
  set ℓ : Fin m → Fin m → E n × ℝ → ℝ := fun i j y =>
    ‖u i‖ ^ 2 * D u b a j y.1 y.2 - ⟪u i, u j⟫ * D u b a i y.1 y.2 with hℓ
  have hℓc : ∀ i j, Continuous (ℓ i j) := by
    intro i j; exact ((hDc j).const_mul _).sub ((hDc i).const_mul _)
  set ψ : E n × ℝ → ℝ := fun y => y.2 + ∑ i, ∑ j, max 0 (-ℓ i j y) with hψ
  have hψc : Continuous ψ := by
    refine continuous_snd.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
    exact continuous_const.max (hℓc i j).neg
  have hψpos : ∀ y ∈ K, 0 < ψ y := by
    intro y hy
    have h0 : 0 ≤ ∑ i, ∑ j, max 0 (-ℓ i j y) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_left _ _
    rcases hy.1.eq_or_lt with h1 | h1
    · have h2 : ∀ i, D u b a i y.1 y.2 = d u b i y.1 := by intro i; rw [← h1]; simp [D, d]
      obtain ⟨i, j, hij⟩ := h.bad y.1 fun i => by rw [← h2]; exact hy.2 i
      have h3 : ℓ i j y = L u b i j y.1 := by simp only [hℓ, h2, L]
      have h4 : 0 < ∑ i, ∑ j, max 0 (-ℓ i j y) := by
        refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => le_max_left _ _)
          ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => le_max_left _ _) ⟨j, Finset.mem_univ _, ?_⟩⟩
        rw [h3]; exact lt_max_of_lt_right (by linarith)
      simp only [hψ]; linarith
    · simp only [hψ]; linarith
  obtain ⟨c, hc, hcK⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, c ≤ ψ y := by
    rcases K.eq_empty_or_nonempty with h1 | h1
    · exact ⟨1, one_pos, by simp [h1]⟩
    · obtain ⟨y, hy, hmin⟩ := hKcomp.exists_isMinOn h1 hψc.continuousOn
      exact ⟨ψ y, hψpos y hy, fun z hz => hmin hz⟩
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ y ∈ K, ‖y.1‖ ≤ M := by
    obtain ⟨M, hM⟩ := hKcomp.isBounded.exists_norm_le
    exact ⟨max M 1, lt_max_of_lt_right one_pos, fun y hy =>
      (norm_fst_le y).trans ((hM y hy).trans (le_max_left _ _))⟩
  -- the tower leans over by the vector `s`
  obtain ⟨s, hs⟩ : ∃ s : E n, 4 * M / c < ‖s‖ := by
    have : Nontrivial (E n) := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      infer_instance
    exact NormedSpace.exists_lt_norm ℝ _ _
  set g : Fin m → ℝ := fun i => a i + ⟪u i, s⟫ with hg
  have hgD : ∀ i x t, D u b g i x t = D u b a i (x + t • s) t := by
    intro i x t; simp only [D, hg, inner_add_right, inner_smul_right]; ring
  have hkg : ∑ i, k i * g i = -A := by
    simp only [hg, mul_add, Finset.sum_add_distrib, hrel, hA]; ring
  -- a bound for the error terms
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K,
      ∑ i, ∑ j, |g i ^ 2 * D u b a j y.1 y.2 - g i * g j * D u b a i y.1 y.2| ≤ C := by
    have hcont : Continuous fun y : E n × ℝ =>
        ∑ i, ∑ j, |g i ^ 2 * D u b a j y.1 y.2 - g i * g j * D u b a i y.1 y.2| :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (((hDc j).const_mul _).sub ((hDc i).const_mul _)).abs
    obtain ⟨C, hC⟩ := (hKcomp.image hcont).isBounded.exists_norm_le
    exact ⟨max C 1, lt_max_of_lt_right one_pos, fun y hy =>
      ((le_abs_self _).trans (hC _ ⟨y, hy, rfl⟩)).trans (le_max_left _ _)⟩
  -- conditions on the slope `e`
  have c1 : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), 0 < c / 2 - e ^ 2 * C :=
    eventually_pos (f := fun e => c / 2 - e ^ 2 * C) (by fun_prop) (by simpa using hc)
  have c2 : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), ∀ i j, i ≠ j →
      0 < ‖ext (e * g i) (u i)‖ * ‖ext (e * g j) (u j)‖ - ((e * g i) * (e * g j) + ⟪u i, u j⟫) := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun e h => absurd hij h
    · have hN : ∀ (e : ℝ) i, ‖ext (e * g i) (u i)‖ = √((e * g i) ^ 2 + ‖u i‖ ^ 2) := by
        intro e i; rw [← norm_ext, Real.sqrt_sq (norm_nonneg _)]
      simp only [hN]
      filter_upwards [eventually_pos (f := fun e => √((e * g i) ^ 2 + ‖u i‖ ^ 2) *
        √((e * g j) ^ 2 + ‖u j‖ ^ 2) - ((e * g i) * (e * g j) + ⟪u i, u j⟫)) (by fun_prop)
        (by simpa [Real.sqrt_sq] using h.ang i j hij)] with e he _ using he
  -- good points with the base
  have c3 : ∀ p q : Fin m, p ≠ q → ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0),
      ∃ x, (∀ i, 0 < d (up u e g) (upb b) i x) ∧ ∀ i, i ≠ p.succ → i ≠ q.succ →
        ∀ j, j ≠ i → 0 < L (up u e g) (upb b) i j x := by
    intro p q hpq
    obtain ⟨x, hx, hxL⟩ := h.good p q hpq
    have hD0 : ∀ i, D u b g i x 0 = d u b i x := by intro i; simp [D, d]
    have hDt : ∀ i, Continuous fun t => D u b g i x t := by intro i; unfold D; fun_prop
    have b1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), ∀ i, 0 < D u b g i x t := by
      rw [Filter.eventually_all]; intro i
      exact eventually_pos (hDt i) (by rw [hD0]; exact hx i)
    have b2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), ∀ i ∈ ({p, q}ᶜ : Finset (Fin m)), ∀ j, j ≠ i →
        0 < ‖u i‖ ^ 2 * D u b g j x t - ⟪u i, u j⟫ * D u b g i x t := by
      rw [Filter.eventually_all_finset]; intro i hi
      rw [Filter.eventually_all]; intro j
      by_cases hj : j = i
      · exact Filter.Eventually.of_forall fun e h => absurd hj h
      · simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        filter_upwards [eventually_pos (((hDt j).const_mul (‖u i‖ ^ 2)).sub ((hDt i).const_mul ⟪u i, u j⟫))
          (by have := hxL i hi.1 hi.2 j hj; simp only [L, ← hD0] at this; exact this)] with t ht _ using ht
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := ((b1.and b2).and self_mem_nhdsWithin).exists
    filter_upwards [good_eventually g _ x t ht hu ht1 ht2, self_mem_nhdsWithin] with e he he0
    have he0' : (0 : ℝ) < e := he0
    refine ⟨_, he.1, fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _ _ j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; rw [L_base_side]; exact mul_pos (by positivity) (hx j)
    · intro h1 h2
      exact he.2 i (by simpa [Finset.mem_compl, not_or] using ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h])⟩)
  -- a point that is good for all sides
  have c4 : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0),
      ∃ x, (∀ i, 0 < d (up u e g) (upb b) i x) ∧ ∀ i, i ≠ 0 →
        ∀ j, j ≠ i → 0 < L (up u e g) (upb b) i j x := by
    have hD1 : ∀ i, D u b g i (-s) 1 = r * ‖u i‖ := by intro i; rw [hgD]; simp [D, ha]
    filter_upwards [good_eventually (b := b) g Finset.univ (-s) 1 one_pos hu
      (fun i => by rw [hD1]; exact mul_pos hr (hun i))
      (fun i _ j hj => by
        rw [hD1, hD1]
        have h1 := h.ang i j hj.symm
        have h2 : ‖u i‖ ^ 2 * (r * ‖u j‖) - ⟪u i, u j⟫ * (r * ‖u i‖) =
          r * ‖u i‖ * (‖u i‖ * ‖u j‖ - ⟪u i, u j⟫) := by ring
        rw [h2]
        exact mul_pos (mul_pos hr (hun i)) (by linarith))] with e he
    refine ⟨_, he.1, fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · intro h; exact absurd rfl h
    · intro _; exact he.2 i (Finset.mem_univ i)
  have c3' : ∀ᶠ e : ℝ in nhdsWithin 0 (Ioi 0), ∀ p q : Fin m, p ≠ q →
      ∃ x, (∀ i, 0 < d (up u e g) (upb b) i x) ∧ ∀ i, i ≠ p.succ → i ≠ q.succ →
        ∀ j, j ≠ i → 0 < L (up u e g) (upb b) i j x := by
    rw [Filter.eventually_all]; intro p
    rw [Filter.eventually_all]; intro q
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun e h => absurd hpq h
    · filter_upwards [c3 p q hpq] with e he _ using he
  obtain ⟨e, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, he⟩ := ((((c1.and c2).and c3').and c4).and self_mem_nhdsWithin).exists
  have he : (0 : ℝ) < e := he
  refine ⟨up u e g, upb b, Fin.cons A k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; refine Fin.cases ?_ (fun i => ?_) i
    · exact hA0
    · exact h.pos i
  · rw [Fin.sum_univ_succ]
    simp only [up, Fin.cons_zero, Fin.cons_succ, smul_ext, ext_sum, ext_add, h.rel]
    have : A * e + ∑ i, k i * (e * g i) = 0 := by
      have : ∑ i, k i * (e * g i) = e * ∑ i, k i * g i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hkg]; ring
    rw [this]; simp only [smul_zero, add_zero]
    ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [ext]
  · -- bounded for all offsets
    intro B
    set Z := |B 0| / e + |∑ i, k i * B i.succ| / (e * A) with hZ
    obtain ⟨R, hR⟩ := (h.bdd fun i => |e * g i| * Z + B i.succ).exists_norm_le
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Z + R, fun p hp => ?_⟩
    obtain ⟨z, x, rfl⟩ := ext_surj p
    have hp0 : 0 ≤ e * z + B 0 := by simpa [d, up, inner_ext] using hp 0
    have hpi : ∀ i : Fin m, 0 ≤ e * g i * z + ⟪u i, x⟫ + B i.succ := by
      intro i; simpa [d, up, inner_ext] using hp i.succ
    have hsum : 0 ≤ ∑ i, k i * B i.succ - e * A * z := by
      have h5 : 0 ≤ ∑ i, k i * (e * g i * z + ⟪u i, x⟫ + B i.succ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (h.pos i).le (hpi i)
      have h6 : ∀ i, k i * (e * g i * z + ⟪u i, x⟫ + B i.succ) =
          k i * g i * (e * z) + k i * ⟪u i, x⟫ + k i * B i.succ := by intro i; ring
      simp only [h6, Finset.sum_add_distrib, hrel, ← Finset.sum_mul, hkg] at h5
      linarith
    have q1 : 0 ≤ |B 0| / e := by positivity
    have q2 : 0 ≤ |∑ i, k i * B i.succ| / (e * A) := by positivity
    have hz : |z| ≤ Z := by
      rw [abs_le]; constructor
      · have : -z ≤ |B 0| / e := by rw [le_div_iff₀ he]; linarith [le_abs_self (B 0)]
        linarith
      · have : z ≤ |∑ i, k i * B i.succ| / (e * A) := by
          rw [le_div_iff₀ (by positivity)]; linarith [le_abs_self (∑ i, k i * B i.succ)]
        linarith
    have hx : ‖x‖ ≤ R := by
      apply hR; intro i
      have h5 := hpi i
      have h6 : e * g i * z ≤ |e * g i| * Z :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _))
      unfold d; linarith
    have h7 : ‖ext z x‖ ≤ |z| + ‖x‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [norm_ext, ← sq_abs z]; nlinarith [abs_nonneg z, norm_nonneg x]
    linarith
  · -- the normals have different directions
    have hb : ∀ j : Fin m, |e * g j| < ‖ext (e * g j) (u j)‖ := by
      intro j
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      rw [norm_ext, sq_abs]; have := hun j; nlinarith
    have h0 : ‖ext e (0 : E n)‖ = e := by
      have := norm_ext e (0 : E n)
      rw [norm_zero, zero_pow two_ne_zero, add_zero] at this
      exact (pow_left_inj₀ (norm_nonneg _) he.le two_ne_zero).1 this
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _
      simp only [up, Fin.cons_zero, Fin.cons_succ, inner_ext, h0, inner_zero_left, add_zero]
      exact mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt (hb j)) he
    · intro _
      simp only [up, Fin.cons_zero, Fin.cons_succ, inner_ext, h0, inner_zero_right, add_zero]
      exact mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt (hb i)) he
    · intro hij
      simp only [up, Fin.cons_succ, inner_ext]
      have := h2 i j fun h => hij (by rw [h])
      linarith
  · -- the good points
    intro p q
    refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
    · intro h; exact absurd rfl h
    · intro _; obtain ⟨x, hx, hxL⟩ := h4; exact ⟨x, hx, fun i hi _ => hxL i hi⟩
    · intro _; obtain ⟨x, hx, hxL⟩ := h4; exact ⟨x, hx, fun i _ hi => hxL i hi⟩
    · intro hpq; exact h3 p q fun h => hpq (by rw [h])
  · -- no point is good for all
    intro p hp
    by_contra hcon
    push Not at hcon
    obtain ⟨z, x, rfl⟩ := ext_surj p
    set t := e * z with ht
    have ht0 : 0 ≤ t := by have := hp 0; rwa [d_base] at this
    have hyK : (x + t • s, t) ∈ K := by
      refine ⟨ht0, fun i => ?_⟩
      have := hp i.succ; rwa [d_side, hgD] at this
    have hxK : (x, (0 : ℝ)) ∈ K := by
      refine ⟨le_rfl, fun i => ?_⟩
      have h5 := hcon 0 i.succ
      rw [L_base_side] at h5
      have h6 := nonneg_of_mul_nonneg_right h5 (by positivity)
      simpa [D, d] using h6
    -- the base needs a small height
    have h5 : t < c / 2 := by
      have h6 : ‖t • s‖ ≤ 2 * M := by
        have : t • s = (x + t • s) - x := by abel
        rw [this]
        have a1 := hM _ hyK; have a2 := hM _ hxK
        exact (norm_sub_le _ _).trans (by simp only at a1 a2; linarith)
      rw [norm_smul, Real.norm_of_nonneg ht0] at h6
      by_contra h7; push Not at h7
      rw [div_lt_iff₀ hc] at hs
      have : c / 2 * ‖s‖ ≤ t * ‖s‖ := mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
      linarith
    -- the sides need a large height
    have h6 : ∑ i, ∑ j, max 0 (-ℓ i j (x + t • s, t)) ≤ e ^ 2 * C := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC _ hyK) (by positivity))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h7 := hcon i.succ j.succ
      rw [L_side_side, ← ht] at h7
      simp only [hgD] at h7
      apply max_le (by positivity)
      have h8 := mul_le_mul_of_nonneg_left (le_abs_self (g i ^ 2 * D u b a j (x + t • s) t -
        g i * g j * D u b a i (x + t • s) t)) (sq_nonneg e)
      simp only [hℓ]; linarith
    have h7 := hcK _ hyK
    simp only [hψ] at h7
    linarith

end tower

/-! ## The solid in dimension 3 -/

section three

/-- The five normals: `x - y + 97`, `4x + y + z`, `3y - z`, `-4x + y + z`, `-x - y + 39`. -/
noncomputable def u3 : Fin 5 → E 3 := ![!₂[1, -1, 0], !₂[4, 1, 1], !₂[0, 3, -1], !₂[-4, 1, 1], !₂[-1, -1, 0]]
noncomputable def b3 : Fin 5 → ℝ := ![97, 0, 0, 0, 39]

lemma inner3 (x y : E 3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

lemma norm3 (x : E 3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]; ring

lemma lt_norm_mul {x y : E 3} (h : ⟪x, y⟫ ^ 2 < ‖x‖ ^ 2 * ‖y‖ ^ 2) : ⟪x, y⟫ < ‖x‖ * ‖y‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity); rw [mul_pow]; exact h

lemma pt0 (a b c : ℝ) : (!₂[a, b, c] : E 3) 0 = a := rfl
lemma pt1 (a b c : ℝ) : (!₂[a, b, c] : E 3) 1 = b := rfl
lemma pt2 (a b c : ℝ) : (!₂[a, b, c] : E 3) 2 = c := rfl

lemma v2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-- The solid in dimension 3. -/
theorem bad_three : ∃ (u : Fin 5 → E 3) (b k : Fin 5 → ℝ), Bad u b k := by
  refine ⟨u3, b3, ![4, 1, 2, 1, 4], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> norm_num
  · ext j; fin_cases j <;> simp [Fin.sum_univ_five, u3] <;> norm_num
  · intro c
    rw [isBounded_iff_forall_norm_le]
    set S := |c 0| + |c 1| + |c 2| + |c 3| + |c 4| with hS
    refine ⟨3 * (8 * S), fun x hx => ?_⟩
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
    simp only [d, u3, inner3, Matrix.cons_val, v2] at h0 h1 h2 h3 h4
    have a0 := le_abs_self (c 0); have a1 := le_abs_self (c 1); have a2 := le_abs_self (c 2)
    have a3 := le_abs_self (c 3); have a4 := le_abs_self (c 4)
    have n0 := abs_nonneg (c 0); have n1 := abs_nonneg (c 1); have n2 := abs_nonneg (c 2)
    have n3 := abs_nonneg (c 3); have n4 := abs_nonneg (c 4)
    have x0 : |x 0| ≤ 8 * S := by rw [abs_le]; constructor <;> linarith
    have x1 : |x 1| ≤ 8 * S := by rw [abs_le]; constructor <;> linarith
    have x2 : |x 2| ≤ 8 * S := by rw [abs_le]; constructor <;> linarith
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm3, ← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2)]
    have hS0 : 0 ≤ 8 * S := (abs_nonneg _).trans x0
    have y0 := pow_le_pow_left₀ (abs_nonneg _) x0 2
    have y1 := pow_le_pow_left₀ (abs_nonneg _) x1 2
    have y2 := pow_le_pow_left₀ (abs_nonneg _) x2 2
    have y3 := sq_nonneg (8 * S)
    linarith [mul_pow 3 (8 * S) 2]
  · intro i j hij
    apply lt_norm_mul
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (norm_num [u3, inner3, norm3, pt0, pt1, pt2, v2])
  · have key : ∀ p : Fin 5, p ≠ 4 → ∃ x, (∀ i, 0 < d u3 b3 i x) ∧
        ∀ i, i ≠ p → ∀ j, j ≠ i → 0 < L u3 b3 i j x := by
      intro p hp
      fin_cases p
      · refine ⟨!₂[0, 20, 20], fun i => ?_, fun i hi j hj => ?_⟩
        · fin_cases i <;> norm_num [d, u3, b3, inner3, pt0, pt1, pt2, v2]
        · fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hi | exact absurd rfl hj | norm_num [L, d, u3, b3, inner3, norm3, pt0, pt1, pt2, v2]
      · refine ⟨!₂[17, 21, 51], fun i => ?_, fun i hi j hj => ?_⟩
        · fin_cases i <;> norm_num [d, u3, b3, inner3, pt0, pt1, pt2, v2]
        · fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hi | exact absurd rfl hj | norm_num [L, d, u3, b3, inner3, norm3, pt0, pt1, pt2, v2]
      · refine ⟨!₂[69 / 4, 86 / 4, 195 / 4], fun i => ?_, fun i hi j hj => ?_⟩
        · fin_cases i <;> norm_num [d, u3, b3, inner3, pt0, pt1, pt2, v2]
        · fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hi | exact absurd rfl hj | norm_num [L, d, u3, b3, inner3, norm3, pt0, pt1, pt2, v2]
      · refine ⟨!₂[0, 38, 60], fun i => ?_, fun i hi j hj => ?_⟩
        · fin_cases i <;> norm_num [d, u3, b3, inner3, pt0, pt1, pt2, v2]
        · fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hi | exact absurd rfl hj | norm_num [L, d, u3, b3, inner3, norm3, pt0, pt1, pt2, v2]
      · exact absurd rfl hp
    intro p q hpq
    by_cases hp : p = 4
    · obtain ⟨x, h1, h2⟩ := key q (fun h => hpq (hp.trans h.symm))
      exact ⟨x, h1, fun i _ hi => h2 i hi⟩
    · obtain ⟨x, h1, h2⟩ := key p hp
      exact ⟨x, h1, fun i hi _ => h2 i hi⟩
  · intro x _
    by_contra hcon
    push Not at hcon
    have h1 := hcon 0 1; have h2 := hcon 1 2; have h3 := hcon 2 3; have h4 := hcon 3 4
    simp only [L, d, u3, b3, inner3, norm3, Matrix.cons_val, v2] at h1 h2 h3 h4
    linarith

end three

/-- In every dimension `n ≥ 3` there are data as required. -/
theorem bad_all (n : ℕ) : ∃ (u : Fin (n + 3 + 2) → E (n + 3)) (b k : Fin (n + 3 + 2) → ℝ), Bad u b k := by
  induction n with
  | zero => exact bad_three
  | succ n ih =>
    obtain ⟨u, b, k, h⟩ := ih
    exact tower h (by omega) (by omega)

/-- **Main theorem.** The conjecture is false in every dimension `n ≥ 3`. -/
theorem not_buchmanValentine (n : ℕ) (hn : 3 ≤ n) : ¬ BuchmanValentine n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨u, b, k, h⟩ := bad_all n
  exact not_BV (by omega) h

/-! ## A test of the definitions: the known theorem with `n + 1` facets -/

lemma convex_hasFoot {n : ℕ} {F : Set (E n)} (hF : Convex ℝ F) : Convex ℝ {x : E n | HasFoot x F} := by
  rintro x ⟨y, hy, h1⟩ x' ⟨y', hy', h2⟩ s t hs ht hst
  have hm := hF hy hy' hs ht hst
  refine ⟨_, hm, fun z hz => ?_⟩
  have a1 : ⟪x - y, z - (s • y + t • y')⟫ = 0 := by
    have : z - (s • y + t • y') = (z - y) - ((s • y + t • y') - y) := by abel
    rw [this, inner_sub_right, h1 z hz, h1 _ hm, sub_zero]
  have a2 : ⟪x' - y', z - (s • y + t • y')⟫ = 0 := by
    have : z - (s • y + t • y') = (z - y') - ((s • y + t • y') - y') := by abel
    rw [this, inner_sub_right, h2 z hz, h2 _ hm, sub_zero]
  have a3 : s • x + t • x' - (s • y + t • y') = s • (x - y) + t • (x' - y') := by
    rw [smul_sub, smul_sub]; abel
  rw [a3, inner_add_left, inner_smul_left, inner_smul_left, a1, a2, mul_zero, mul_zero, add_zero]

/-- With `n + 1` in place of `n` the statement is true (E. O. Buchman and F. A. Valentine, Theorem 1). It follows
from Helly's theorem. -/
theorem buchmanValentine_theorem_one {n : ℕ} {P : Set (E n)} (hP : IsPolytope P) (hfin : (facets P).Finite)
    (h : ∀ A ⊆ facets P, A.encard ≤ n + 1 → ∃ x ∈ P, ∀ F ∈ A, HasFoot x F) :
    ∃ x ∈ P, ∀ F ∈ facets P, HasFoot x F := by
  classical
  have hconv : Convex ℝ P := by
    obtain ⟨-, -, H, rfl⟩ := hP
    intro x hx y hy s t hs ht hst q hq
    have : ⟪q.1, s • x + t • y⟫ + q.2 = s * (⟪q.1, x⟫ + q.2) + t * (⟪q.1, y⟫ + q.2) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]; linear_combination (-q.2) * hst
    rw [this]; exact add_nonneg (mul_nonneg hs (hx q hq)) (mul_nonneg ht (hy q hq))
  set S := hfin.toFinset with hS
  by_cases hc : S.card ≤ n + 1
  · exact h _ subset_rfl (by rw [hfin.encard_eq_coe_toFinset_card]; exact_mod_cast hc)
  · have := Convex.helly_theorem' (𝕜 := ℝ) (F := fun F : Set (E n) => P ∩ {x | HasFoot x F}) (s := S)
      (fun F hF => hconv.inter (convex_hasFoot ((hfin.mem_toFinset.1 hF).2.1.convex hconv)))
      (fun I hI hIc => by
        rw [finrank_euclideanSpace_fin] at hIc
        obtain ⟨x, hx, hF⟩ := h (I : Set (Set (E n))) (fun F hF => hfin.mem_toFinset.1 (hI hF))
          (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hIc)
        exact ⟨x, by simp only [Set.mem_iInter]; exact fun F hFI => ⟨hx, hF F hFI⟩⟩)
    obtain ⟨x, hx⟩ := this
    simp only [Set.mem_iInter] at hx
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨F0, hF0⟩ := hne
    exact ⟨x, (hx F0 hF0).1, fun F hF => (hx F (hfin.mem_toFinset.2 hF)).2⟩

end Perpendiculars

#print axioms Perpendiculars.not_buchmanValentine
#print axioms Perpendiculars.buchmanValentine_theorem_one
