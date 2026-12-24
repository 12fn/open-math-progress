import Mathlib

/-!
# How many points build a point of a p-convex hull, 0 < p < 1

A set is `p`-convex if it contains `a x + b y` for all its points `x, y` and all `a, b ≥ 0` with
`a ^ p + b ^ p = 1`. The `p`-convex hull of `A` is the intersection of all `p`-convex sets that contain `A`.

* `exists_affineIndependent`: if 0 lies in the hull of `A`, every point of the hull is a `p`-convex
  combination of affinely independent points of `A`.
* `mem_pConvexHull_iff_card_le`: so in dimension `n` at most `n + 1` points are needed.
* `mem_pConvexHull_iff`, `zero_mem_pConvexHull_iff`: the hull in coordinates, and when it contains 0.
* `sharp`: `n + 1` cannot be replaced by a smaller number.
* `no_bound`, `all_needed`: the condition on 0 is needed.

The proof (`exists_indep`): among the representations of `x` by affinely independent points with
`∑ l i ^ p ≤ 1`, take one with the largest sum of coefficients. If its sum of `p`-th powers were smaller
than 1, there would be a direction in which the sum of the coefficients still grows (`direction`).
-/

open Set Filter Topology
noncomputable section
namespace PConvexHull

/-! ## 1. Coefficient vectors on a finite family of points -/

section core
variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] {P : ι → E} {p : ℝ}

/-- The points `P i` with `i ∈ S` are affinely independent, written out with coefficients. -/
def Indep (P : ι → E) (S : Set ι) : Prop :=
  ∀ e : ι → ℝ, (∀ i ∉ S, e i = 0) → ∑ i, e i • P i = 0 → ∑ i, e i = 0 → e = 0

lemma Indep.mono {S T : Set ι} (h : Indep P T) (hST : S ⊆ T) : Indep P S :=
  fun e he => h e fun i hi => he i fun hS => hi (hST hS)

omit [Fintype ι] in
/-- Move from `l` in the direction `-e` until the first coordinate in `D` becomes 0. -/
lemma push {D : Finset ι} {l e : ι → ℝ} (hl : ∀ i ∈ D, 0 < l i) (he : ∃ i ∈ D, 0 < e i) :
    ∃ r : ℝ, 0 < r ∧ (∀ i ∈ D, 0 ≤ l i - r * e i) ∧ ∃ j ∈ D, 0 < e j ∧ l j - r * e j = 0 := by
  classical
  obtain ⟨i, hi, hei⟩ := he
  obtain ⟨j, hj, hmin⟩ := (D.filter fun i => 0 < e i).exists_min_image (fun i => l i / e i)
    ⟨i, by simp [hi, hei]⟩
  simp only [Finset.mem_filter] at hj hmin
  refine ⟨l j / e j, div_pos (hl j hj.1) hj.2, fun k hk => ?_, j, hj.1, hj.2, ?_⟩
  · rcases le_or_gt (e k) 0 with h | h
    · have := mul_nonneg (div_pos (hl j hj.1) hj.2).le (neg_nonneg.2 h)
      have := hl k hk
      linarith
    · have := hmin k ⟨hk, h⟩
      rw [le_div_iff₀ h] at this
      linarith
  · rw [div_mul_cancel₀ _ hj.2.ne']; ring

lemma comb_sub (l e : ι → ℝ) (r : ℝ) :
    ∑ i, (l i - r * e i) • P i = ∑ i, l i • P i - r • ∑ i, e i • P i := by
  simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul]

/-- A sum of `p`-th powers is concave: if `l` lies between `l - r e` and `l + s e`, one of the two
has a sum of `p`-th powers that is not larger. -/
lemma concave_step (hp0 : 0 < p) (hp1 : p < 1) {l e : ι → ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h1 : ∀ i, 0 ≤ l i - r * e i) (h2 : ∀ i, 0 ≤ l i - s * -e i) (hl : ∑ i, l i ^ p ≤ 1) :
    ∑ i, (l i - r * e i) ^ p ≤ 1 ∨ ∑ i, (l i - s * -e i) ^ p ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hrs : 0 < r + s := by positivity
  have key : ∀ i, s / (r + s) * (l i - r * e i) ^ p + r / (r + s) * (l i - s * -e i) ^ p
      ≤ l i ^ p := fun i => by
    have := (Real.concaveOn_rpow hp0.le hp1.le).2 (h1 i) (h2 i) (by positivity : 0 ≤ s / (r + s))
      (by positivity : 0 ≤ r / (r + s)) (by field_simp; ring)
    simp only [smul_eq_mul] at this
    have he : s / (r + s) * (l i - r * e i) + r / (r + s) * (l i - s * -e i) = l i := by
      field_simp; ring
    rwa [he] at this
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have a1 : 0 < s / (r + s) := by positivity
  have a2 : 0 < r / (r + s) := by positivity
  have a3 : s / (r + s) + r / (r + s) = 1 := by field_simp; ring
  nlinarith [mul_lt_mul_of_pos_left hcon.1 a1, mul_lt_mul_of_pos_left hcon.2 a2]

/-- Step 1. A combination with `∑ l i ^ p ≤ 1` can be reduced to affinely independent points. -/
lemma reduce (hp0 : 0 < p) (hp1 : p < 1) {x : E} : ∀ (n : ℕ) (l : ι → ℝ),
    (Finset.univ.filter fun i => l i ≠ 0).card = n → (∀ i, 0 ≤ l i) → ∑ i, l i • P i = x →
    ∑ i, l i ^ p ≤ 1 →
    ∃ l' : ι → ℝ, (∀ i, 0 ≤ l' i) ∧ ∑ i, l' i • P i = x ∧ ∑ i, l' i ^ p ≤ 1 ∧
      Indep P {i | l' i ≠ 0} := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hn hl hx hf
  by_cases hG : Indep P {i | l i ≠ 0}
  · exact ⟨l, hl, hx, hf, hG⟩
  simp only [Indep, not_forall] at hG
  obtain ⟨e, he, hP, hs, hne⟩ := hG
  simp only [mem_ofPred_eq, not_not] at he
  have hpos : ∃ i ∈ Finset.univ, 0 < e i := by
    by_contra h
    push Not at h
    exact hne (funext fun i => (Finset.sum_eq_zero_iff_of_nonpos h).1 hs i (Finset.mem_univ i))
  have hneg : ∃ i ∈ Finset.univ, 0 < -e i := by
    by_contra h
    push Not at h
    refine hne (funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j hj => ?_).1 hs i
      (Finset.mem_univ i))
    have := h j hj; linarith
  have hD : ∀ i ∈ Finset.univ.filter (fun i => l i ≠ 0), 0 < l i := fun i hi =>
    lt_of_le_of_ne (hl i) (Ne.symm (Finset.mem_filter.1 hi).2)
  have hsub : ∀ i, e i ≠ 0 → i ∈ Finset.univ.filter (fun i => l i ≠ 0) := fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => hi (he i h)
  have ext : ∀ (e' : ι → ℝ) (r : ℝ), (∀ i, l i = 0 → e' i = 0) →
      (∀ i ∈ Finset.univ.filter (fun i => l i ≠ 0), 0 ≤ l i - r * e' i) → ∀ i, 0 ≤ l i - r * e' i := by
    intro e' r h1 h2 i
    by_cases h : l i = 0
    · simp [h, h1 i h]
    · exact h2 i (by simp [h])
  have fin : ∀ (e' : ι → ℝ) (r : ℝ), (∀ i, l i = 0 → e' i = 0) → ∑ i, e' i • P i = 0 →
      (∀ i, 0 ≤ l i - r * e' i) → (∃ j, 0 < e' j ∧ l j - r * e' j = 0) →
      ∑ i, (l i - r * e' i) ^ p ≤ 1 →
      ∃ l' : ι → ℝ, (∀ i, 0 ≤ l' i) ∧ ∑ i, l' i • P i = x ∧ ∑ i, l' i ^ p ≤ 1 ∧
        Indep P {i | l' i ≠ 0} := by
    rintro e' r h1 h2 h3 ⟨j, hj, hj0⟩ h4
    refine ih _ ?_ (fun i => l i - r * e' i) rfl h3 (by rw [comb_sub, h2, hx]; simp) h4
    rw [← hn]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun i hi => ?_) |>.2 ⟨j, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun h => hi (by simp [h, h1 i h])
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hj.ne' (h1 j h)
    · simp [hj0]
  obtain ⟨i, -, hi⟩ := hpos
  obtain ⟨k, -, hk⟩ := hneg
  obtain ⟨r, hr, hr1, j, -, hj, hj0⟩ := push hD ⟨i, hsub i hi.ne', hi⟩
  obtain ⟨s, hs', hs1, j', -, hj', hj0'⟩ := push (e := fun i => -e i) hD
    ⟨k, hsub k (by intro h; simp [h] at hk), hk⟩
  have hen : ∀ i, l i = 0 → -e i = 0 := fun i hi => by simp [he i hi]
  rcases concave_step hp0 hp1 hr hs' (ext e r he hr1) (ext _ s hen hs1) hf with h | h
  · exact fin e r he hP (ext e r he hr1) ⟨j, hj, hj0⟩ h
  · exact fin (fun i => -e i) s hen (by simp [hP]) (ext _ s hen hs1) ⟨j', hj', hj0'⟩ h

/-- Step 2. If 0 is a non-negative combination `c`, there is a direction `d` out of `l` that increases
the sum of the coefficients and keeps the points affinely independent. -/
lemma direction {l : ι → ℝ} (hG : Indep P {i | l i ≠ 0}) : ∀ (n : ℕ) (c : ι → ℝ),
    (Finset.univ.filter fun i => l i = 0 ∧ c i ≠ 0).card = n →
    (∀ i, l i = 0 → 0 ≤ c i) → ∑ i, c i • P i = 0 → 0 < ∑ i, c i →
    ∃ d : ι → ℝ, (∀ i, l i = 0 → 0 ≤ d i) ∧ ∑ i, d i • P i = 0 ∧ 0 < ∑ i, d i ∧
      Indep P {i | l i ≠ 0 ∨ d i ≠ 0} := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hn hc hP hs
  by_cases hI : Indep P {i | l i ≠ 0 ∨ c i ≠ 0}
  · exact ⟨c, hc, hP, hs, hI⟩
  simp only [Indep, not_forall] at hI
  obtain ⟨e, he, heP, hes, hne⟩ := hI
  simp only [mem_ofPred_eq, not_or, not_not] at he
  have hD : ∀ i ∈ Finset.univ.filter (fun i => l i = 0 ∧ c i ≠ 0), 0 < c i := fun i hi => by
    have := (Finset.mem_filter.1 hi).2
    exact lt_of_le_of_ne (hc i this.1) (Ne.symm this.2)
  -- the statement for a direction `e'` with a positive coordinate outside the support of `l`
  have fin : ∀ e' : ι → ℝ, (∀ i, l i = 0 ∧ c i = 0 → e' i = 0) → ∑ i, e' i • P i = 0 →
      ∑ i, e' i = 0 → (∃ i, l i = 0 ∧ 0 < e' i) →
      ∃ d : ι → ℝ, (∀ i, l i = 0 → 0 ≤ d i) ∧ ∑ i, d i • P i = 0 ∧ 0 < ∑ i, d i ∧
        Indep P {i | l i ≠ 0 ∨ d i ≠ 0} := by
    rintro e' h1 h2 h3 ⟨i, hi, hei⟩
    obtain ⟨r, hr, hr1, j, hjD, hj, hj0⟩ := push hD (e := e')
      ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
             exact ⟨hi, fun h => hei.ne' (h1 i ⟨hi, h⟩)⟩, hei⟩
    refine ih _ ?_ (fun i => c i - r * e' i) rfl (fun k hk => ?_) (by rw [comb_sub, h2, hP]; simp) ?_
    · rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.2 ⟨j, hjD, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact ⟨hk.1, fun h => hk.2 (by simp [h, h1 k ⟨hk.1, h⟩])⟩
      · simp [hj0]
    · by_cases h : c k = 0
      · simp [h, h1 k ⟨hk, h⟩]
      · exact hr1 k (by simp [hk, h])
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h3]; simpa using hs
  have hout : ∃ i, l i = 0 ∧ e i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (hG e (fun i hi => h i (by simpa using hi)) heP hes)
  obtain ⟨i, hi, hei⟩ := hout
  rcases lt_or_gt_of_ne hei with h | h
  · exact fin (fun i => -e i) (fun i hi => by simp [he i hi]) (by simp [heP]) (by simp [hes])
      ⟨i, hi, by simpa using h⟩
  · exact fin e he heP hes ⟨i, hi, h⟩

lemma isClosed_comb (P : ι → E) (x : E) : IsClosed {l : ι → ℝ | ∑ i, l i • P i = x} := by
  classical
  by_cases h : ∃ l₀ : ι → ℝ, ∑ i, l₀ i • P i = x
  · obtain ⟨l₀, h₀⟩ := h
    let L := Fintype.linearCombination ℝ P
    have hc : IsClosed ((LinearMap.ker L : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ)) :=
      Submodule.closed_of_finiteDimensional _
    have : {l : ι → ℝ | ∑ i, l i • P i = x} = (fun l => l - l₀) ⁻¹' (LinearMap.ker L : Set (ι → ℝ)) := by
      ext l
      simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_sub, L,
        Fintype.linearCombination_apply, h₀, sub_eq_zero]
    rw [this]
    exact hc.preimage (by fun_prop)
  · convert isClosed_empty
    ext l
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun hl => h ⟨l, hl⟩

lemma isClosed_indep (P : ι → E) : IsClosed {l : ι → ℝ | Indep P {i | l i ≠ 0}} := by
  have : {l : ι → ℝ | Indep P {i | l i ≠ 0}} =
      ⋃ S : {S : Set ι // Indep P S}, {l : ι → ℝ | ∀ i ∉ S.1, l i = 0} := by
    ext l
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h; exact ⟨⟨_, h⟩, fun i hi => by simpa using hi⟩
    · rintro ⟨S, hS⟩
      exact S.2.mono fun i hi => by by_contra h; exact hi (hS i h)
  rw [this]
  refine isClosed_iUnion_of_finite fun S => ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const

/-- **The main step.** `x = ∑ l i P i` with `l ≥ 0` and `∑ l i ^ p ≤ 1`, and 0 is a non-negative
combination of the points, not all coefficients 0. Then `x` is a combination of affinely independent
points `P i` with `∑ l i ^ p = 1`. -/
theorem exists_indep (hp0 : 0 < p) (hp1 : p < 1) {x : E} {l c : ι → ℝ} (hl : ∀ i, 0 ≤ l i)
    (hx : ∑ i, l i • P i = x) (hf : ∑ i, l i ^ p ≤ 1) (hc : ∀ i, 0 ≤ c i) (hcP : ∑ i, c i • P i = 0)
    (hcs : 0 < ∑ i, c i) :
    ∃ l' : ι → ℝ, (∀ i, 0 ≤ l' i) ∧ ∑ i, l' i • P i = x ∧ ∑ i, l' i ^ p = 1 ∧
      Indep P {i | l' i ≠ 0} := by
  have hcont : Continuous fun l : ι → ℝ => ∑ i, l i ^ p :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).rpow_const fun _ => Or.inr hp0.le
  let G : Set (ι → ℝ) := {l | (∀ i, 0 ≤ l i) ∧ ∑ i, l i • P i = x ∧ ∑ i, l i ^ p ≤ 1 ∧
    Indep P {i | l i ≠ 0}}
  have hclosed : IsClosed G := by
    refine IsClosed.and ?_ ((isClosed_comb P x).and ((isClosed_le hcont continuous_const).and
      (isClosed_indep P)))
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hcomp : IsCompact G := by
    refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
    rintro l ⟨h1, -, h3, -⟩
    refine ⟨h1, fun i => ?_⟩
    have : l i ^ p ≤ 1 := (Finset.single_le_sum (f := fun i => l i ^ p)
      (fun j _ => Real.rpow_nonneg (h1 j) p) (Finset.mem_univ i)).trans h3
    by_contra h
    exact absurd this (not_le.2 (Real.one_lt_rpow (not_le.1 h) hp0))
  obtain ⟨l₁, h₁⟩ := reduce hp0 hp1 _ l rfl hl hx hf
  obtain ⟨m, ⟨hm0, hmx, hmf, hmG⟩, hmax⟩ := hcomp.exists_isMaxOn (f := fun l => ∑ i, l i) ⟨l₁, h₁⟩
    (by fun_prop)
  refine ⟨m, hm0, hmx, hmf.antisymm (not_lt.1 fun hlt => ?_), hmG⟩
  obtain ⟨d, hd0, hdP, hds, hdG⟩ := direction hmG _ c rfl (fun i _ => hc i) hcP hcs
  have hpath : Continuous fun s : ℝ => fun i => m i + s * d i := by fun_prop
  have e1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∑ i, (m i + s * d i) ^ p < 1 := by
    have : Tendsto (fun s : ℝ => ∑ i, (m i + s * d i) ^ p) (𝓝 0) (𝓝 (∑ i, m i ^ p)) := by
      have := (hcont.comp hpath).tendsto 0
      simpa [Function.comp_def] using this
    exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const hlt
  have e2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ m i + s * d i := by
    refine eventually_all.2 fun i => ?_
    rcases (hm0 i).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← h, zero_add]
      exact mul_nonneg (le_of_lt hs) (hd0 i h.symm)
    · have : Tendsto (fun s : ℝ => m i + s * d i) (𝓝 0) (𝓝 (m i)) := by
        have := ((continuous_apply i).comp hpath).tendsto 0
        simpa [Function.comp_def] using this
      filter_upwards [(this.mono_left nhdsWithin_le_nhds).eventually_const_lt h] with s hs
      exact hs.le
  obtain ⟨s, h1, h2, hs⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
  have hmem : (fun i => m i + s * d i) ∈ G := by
    refine ⟨h2, ?_, h1.le, hdG.mono fun i hi => ?_⟩
    · have := comb_sub (P := P) m d (-s)
      simpa [hdP, hmx] using this
    · by_contra h
      simp only [mem_ofPred_eq, not_or, not_not] at h
      exact hi (by simp [h.1, h.2])
  have := hmax hmem
  simp only [mem_ofPred_eq, Finset.sum_add_distrib, ← Finset.mul_sum] at this
  have := mul_pos (mem_Ioi.1 hs) hds
  linarith

end core

/-! ## 2. The p-convex hull -/

section hull
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : ℝ} {A : Set E} {x : E}

/-- `B` is `p`-convex: it contains `a x + b y` for all `x, y ∈ B`, `a, b ≥ 0` with `a ^ p + b ^ p = 1`. -/
def IsPConvex (p : ℝ) (B : Set E) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ p + b ^ p = 1 → a • x + b • y ∈ B

/-- The `p`-convex hull of `A`: the intersection of all `p`-convex sets that contain `A`. -/
def pConvexHull (p : ℝ) (A : Set E) : Set E := ⋂₀ {B | A ⊆ B ∧ IsPConvex p B}

lemma subset_pConvexHull : A ⊆ pConvexHull p A := fun _ ha _ hB => hB.1 ha

lemma isPConvex_pConvexHull : IsPConvex p (pConvexHull p A) :=
  fun x hx y hy a b ha hb h B hB => hB.2 x (hx B hB) y (hy B hB) a b ha hb h

/-- A `p`-convex set contains `t x` for all its points `x` and all `0 < t ≤ 1` (`p < 1`). -/
lemma IsPConvex.smul_mem (hp0 : 0 < p) (hp1 : p < 1) {B : Set E} (hB : IsPConvex p B) (hx : x ∈ B)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : t • x ∈ B := by
  -- the numbers `a + b` with `a ^ p + b ^ p = 1` fill `[q, 1]`, where `q = 2 ^ (1 - 1 / p) < 1`
  set c : ℝ := (1 / 2 : ℝ) ^ (1 / p) with hc
  have hc0 : 0 < c := by positivity
  have hcp : c ^ p = 1 / 2 := by
    rw [hc, ← Real.rpow_mul (by norm_num)]; field_simp; simp
  have hc2 : c < 1 / 2 := by
    have := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      ((one_lt_div hp0).2 hp1)
    simpa [hc] using this
  have step : ∀ t : ℝ, 2 * c ≤ t → t ≤ 1 → ∀ x ∈ B, t • x ∈ B := by
    intro t h1 h2 x hx
    let g : ℝ → ℝ := fun a => a + (1 - a ^ p) ^ (1 / p)
    have hg : ContinuousOn g (Icc 0 c) := by
      refine continuousOn_id.add (ContinuousOn.rpow_const ?_ fun _ _ => Or.inr (by positivity))
      exact continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ => Or.inr hp0.le)
    have g0 : g 0 = 1 := by simp [g, Real.zero_rpow hp0.ne']
    have gc : g c = 2 * c := by
      simp only [g, hcp]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← hc]; ring
    obtain ⟨a, ha, hat⟩ := intermediate_value_Icc' hc0.le hg (show t ∈ Icc (g c) (g 0) by
      rw [g0, gc]; exact ⟨h1, h2⟩)
    have hap : a ^ p ≤ 1 := by
      have := Real.rpow_le_rpow ha.1 ha.2 hp0.le
      rw [hcp] at this; linarith
    have := hB x hx x hx a ((1 - a ^ p) ^ (1 / p)) ha.1 (Real.rpow_nonneg (by linarith) _) (by
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hp0.ne', Real.rpow_one]; ring)
    rwa [← add_smul, show a + (1 - a ^ p) ^ (1 / p) = t from hat] at this
  have pow : ∀ n : ℕ, (2 * c) ^ n • x ∈ B := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', mul_smul]; exact step _ le_rfl (by linarith) _ ih
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one ht0 ht1 (by positivity) (by linarith : 2 * c < 1)
  have hq : 0 < (2 * c) ^ n := by positivity
  have := step (t / (2 * c) ^ n) (by rw [le_div_iff₀ hq, ← pow_succ']; exact hn1.le)
    ((div_le_one hq).2 hn2) _ (pow n)
  rwa [smul_smul, div_mul_cancel₀ _ hq.ne'] at this

/-- `p`-convex combinations of several points stay in a `p`-convex set. -/
lemma IsPConvex.sum_mem (hp0 : 0 < p) {B : Set E} (hB : IsPConvex p B) (t : Finset E) :
    ∀ w : E → ℝ, (∀ a ∈ t, a ∈ B) → (∀ a ∈ t, 0 ≤ w a) → ∑ a ∈ t, w a ^ p = 1 →
    ∑ a ∈ t, w a • a ∈ B := by
  classical
  induction t using Finset.induction_on with
  | empty => intro w _ _ h; simp at h
  | insert b t hb ih =>
    intro w hA hw hs
    rw [Finset.sum_insert hb] at hs ⊢
    have hw' : ∀ a ∈ t, 0 ≤ w a := fun a ha => hw a (Finset.mem_insert_of_mem ha)
    set s := ∑ a ∈ t, w a ^ p with hsdef
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun a ha => Real.rpow_nonneg (hw' a ha) p
    have hwb := hw b (Finset.mem_insert_self _ _)
    rcases hs0.eq_or_lt with h | h
    · have hz : ∀ a ∈ t, w a = 0 := fun a ha => by
        have := (Finset.sum_eq_zero_iff_of_nonneg
          fun a ha => Real.rpow_nonneg (hw' a ha) p).1 h.symm a ha
        exact ((Real.rpow_eq_zero (hw' a ha) hp0.ne').1 this)
      have hb1 : w b = 1 := by
        have h1 : w b ^ p = 1 := by linarith
        rw [← Real.rpow_rpow_inv hwb hp0.ne', h1, Real.one_rpow]
      rw [Finset.sum_eq_zero fun a ha => by rw [hz a ha, zero_smul], hb1]
      simpa using hA b (Finset.mem_insert_self _ _)
    · set r := s ^ (1 / p) with hr
      have hr0 : 0 < r := by positivity
      have hrp : r ^ p = s := by
        rw [hr, ← Real.rpow_mul hs0, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have h1 := ih (fun a => w a / r) (fun a ha => hA a (Finset.mem_insert_of_mem ha))
        (fun a ha => div_nonneg (hw' a ha) hr0.le) (by
          rw [Finset.sum_congr rfl fun a ha => Real.div_rpow (hw' a ha) hr0.le p, ← Finset.sum_div,
            hrp, ← hsdef, div_self h.ne'])
      have h2 := hB b (hA b (Finset.mem_insert_self _ _)) _ h1 (w b) r hwb hr0.le (by rw [hrp, hs])
      rw [Finset.smul_sum] at h2
      convert h2 using 2
      exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_div_cancel₀ _ hr0.ne']

/-- **The hull in coordinates.** For `0 < p < 1` the hull consists of the sums `∑ w a • a` over
different points of `A` with `w ≥ 0`, not all 0, and `∑ w a ^ p ≤ 1`. -/
theorem mem_pConvexHull_iff (hp0 : 0 < p) (hp1 : p < 1) : x ∈ pConvexHull p A ↔
    ∃ (t : Finset E) (w : E → ℝ), (t : Set E) ⊆ A ∧ (∀ a, 0 ≤ w a) ∧ (∀ a ∉ t, w a = 0) ∧
      (∃ a, 0 < w a) ∧ ∑ a ∈ t, w a ^ p ≤ 1 ∧ ∑ a ∈ t, w a • a = x := by
  classical
  constructor
  · intro hx
    let H : Set E := {y | ∃ (t : Finset E) (w : E → ℝ), (t : Set E) ⊆ A ∧ (∀ a, 0 ≤ w a) ∧
      (∀ a ∉ t, w a = 0) ∧ (∃ a, 0 < w a) ∧ ∑ a ∈ t, w a ^ p ≤ 1 ∧ ∑ a ∈ t, w a • a = y}
    refine hx H ⟨fun a ha => ?_, ?_⟩
    · refine ⟨{a}, fun b => if b = a then 1 else 0, by simpa using ha, fun b => ?_, fun b hb => ?_,
        ⟨a, by simp⟩, by simp, by simp⟩
      · dsimp only; split_ifs <;> norm_num
      · simp at hb; simp [hb]
    · rintro _ ⟨t, w, htA, hw, hwt, ⟨i, hi⟩, hs, rfl⟩ _ ⟨u, v, huA, hv, hvu, ⟨j, hj⟩, hs', rfl⟩ a b ha hb
        hab
      refine ⟨t ∪ u, fun i => a * w i + b * v i, by simp [htA, huA], fun i => ?_, fun i hi => ?_, ?_,
        ?_, ?_⟩
      · have := hw i; have := hv i; positivity
      · simp only [Finset.mem_union, not_or] at hi; simp [hwt i hi.1, hvu i hi.2]
      · rcases ha.eq_or_lt with h | h
        · refine ⟨j, ?_⟩
          have : 0 < b := lt_of_le_of_ne hb fun hb => by
            simp [← h, ← hb, Real.zero_rpow hp0.ne'] at hab
          have := hw j; positivity
        · refine ⟨i, ?_⟩
          have := hv i; positivity
      · have e1 : ∑ i ∈ t ∪ u, w i ^ p = ∑ i ∈ t, w i ^ p :=
          (Finset.sum_subset Finset.subset_union_left fun i _ hi => by
            rw [hwt i hi, Real.zero_rpow hp0.ne']).symm
        have e2 : ∑ i ∈ t ∪ u, v i ^ p = ∑ i ∈ u, v i ^ p :=
          (Finset.sum_subset Finset.subset_union_right fun i _ hi => by
            rw [hvu i hi, Real.zero_rpow hp0.ne']).symm
        calc ∑ i ∈ t ∪ u, (a * w i + b * v i) ^ p
            ≤ ∑ i ∈ t ∪ u, (a ^ p * w i ^ p + b ^ p * v i ^ p) := Finset.sum_le_sum fun i _ => by
              rw [← Real.mul_rpow ha (hw i), ← Real.mul_rpow hb (hv i)]
              exact Real.rpow_add_le_add_rpow (mul_nonneg ha (hw i)) (mul_nonneg hb (hv i)) hp0.le hp1.le
          _ = a ^ p * ∑ i ∈ t, w i ^ p + b ^ p * ∑ i ∈ u, v i ^ p := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
          _ ≤ a ^ p * 1 + b ^ p * 1 := by gcongr
          _ = 1 := by linarith
      · have e1 : ∑ i ∈ t ∪ u, w i • i = ∑ i ∈ t, w i • i :=
          (Finset.sum_subset Finset.subset_union_left fun i _ hi => by rw [hwt i hi, zero_smul]).symm
        have e2 : ∑ i ∈ t ∪ u, v i • i = ∑ i ∈ u, v i • i :=
          (Finset.sum_subset Finset.subset_union_right fun i _ hi => by rw [hvu i hi, zero_smul]).symm
        simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, e1, e2]
  · rintro ⟨t, w, htA, hw, hwt, ⟨i, hi⟩, hs, rfl⟩ B ⟨hAB, hB⟩
    have hit : i ∈ t := by by_contra h; exact hi.ne' (hwt i h)
    set s := ∑ a ∈ t, w a ^ p with hsdef
    have hs0 : 0 < s := Finset.sum_pos' (fun a _ => Real.rpow_nonneg (hw a) p)
      ⟨i, hit, Real.rpow_pos_of_pos hi p⟩
    set r := s ^ (1 / p) with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := Real.rpow_le_one hs0.le hs (by positivity)
    have hrp : r ^ p = s := by
      rw [hr, ← Real.rpow_mul hs0.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have h1 := hB.sum_mem hp0 t (fun a => w a / r) (fun a ha => hAB (htA ha))
      (fun a _ => div_nonneg (hw a) hr0.le) (by
        rw [Finset.sum_congr rfl fun a _ => Real.div_rpow (hw a) hr0.le p, ← Finset.sum_div,
          hrp, ← hsdef, div_self hs0.ne'])
    have h2 := hB.smul_mem hp0 hp1 h1 hr0 hr1
    rw [Finset.smul_sum] at h2
    convert h2 using 1
    exact Finset.sum_congr rfl fun a _ => by rw [smul_smul, mul_div_cancel₀ _ hr0.ne']

/-- 0 lies in the `p`-convex hull exactly if it lies in the ordinary convex hull. -/
theorem zero_mem_pConvexHull_iff (hp0 : 0 < p) (hp1 : p < 1) :
    (0 : E) ∈ pConvexHull p A ↔ (0 : E) ∈ convexHull ℝ A := by
  classical
  constructor
  · intro h
    obtain ⟨t, w, htA, hw, hwt, ⟨i, hi⟩, -, h0⟩ := (mem_pConvexHull_iff hp0 hp1).1 h
    have hit : i ∈ t := by by_contra h; exact hi.ne' (hwt i h)
    have hs0 : 0 < ∑ a ∈ t, w a := Finset.sum_pos' (fun a _ => hw a) ⟨i, hit, hi⟩
    have := t.centerMass_mem_convexHull (R := ℝ) (w := w) (z := id) (fun a _ => hw a) hs0
      (fun a ha => htA ha)
    simpa [Finset.centerMass, h0] using this
  · intro h
    rw [convexHull_eq_union_convexHull_finite_subsets] at h
    simp only [mem_iUnion] at h
    obtain ⟨t, htA, h⟩ := h
    obtain ⟨w, hw, hs, h0⟩ := Finset.mem_convexHull'.1 h
    set s := ∑ a ∈ t, w a ^ p with hsdef
    have hnn : ∀ a ∈ t, 0 ≤ w a ^ p := fun a ha => Real.rpow_nonneg (hw a ha) p
    have hs0 : 0 < s := by
      by_contra hcon
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
        (le_antisymm (not_lt.1 hcon) (Finset.sum_nonneg hnn))
      rw [Finset.sum_eq_zero fun a ha => (Real.rpow_eq_zero (hw a ha) hp0.ne').1 (h1 a ha)] at hs
      norm_num at hs
    set r := s ^ (1 / p) with hr
    have hr0 : 0 < r := by positivity
    have hrp : r ^ p = s := by
      rw [hr, ← Real.rpow_mul hs0.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have h1 := (isPConvex_pConvexHull (p := p) (A := A)).sum_mem hp0 t (fun a => w a / r)
      (fun a ha => subset_pConvexHull (htA ha)) (fun a ha => div_nonneg (hw a ha) hr0.le) (by
        rw [Finset.sum_congr rfl fun a ha => Real.div_rpow (hw a ha) hr0.le p, ← Finset.sum_div,
          hrp, ← hsdef, div_self hs0.ne'])
    have h2 : ∑ a ∈ t, (w a / r) • a = r⁻¹ • ∑ a ∈ t, w a • a := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [smul_smul]; congr 1; ring
    rwa [h2, h0, smul_zero] at h1

lemma Indep.affineIndependent {ι : Type*} [Fintype ι] {P : ι → E} {S : Set ι} (h : Indep P S) :
    AffineIndependent ℝ fun i : S => P i := by
  classical
  rw [affineIndependent_iff]
  intro s w hs hP j hj
  have := h (fun i => ∑ k ∈ s, if k.1 = i then w k else 0) (fun i hi => ?_) ?_ ?_
  · have h1 := congrFun this j.1
    simp only [Pi.zero_apply, Subtype.val_inj] at h1
    simpa [hj] using h1
  · exact Finset.sum_eq_zero fun k _ => if_neg fun hk => hi (by rw [← hk]; exact k.2)
  · simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    simpa [ite_smul] using hP
  · rw [Finset.sum_comm]
    simpa using hs

/-- **Theorem 1.** Let `0 < p < 1`, and let 0 lie in the `p`-convex hull of `A`. Then every point of the
hull is a `p`-convex combination, with positive coefficients, of affinely independent points of `A`. -/
theorem exists_affineIndependent (hp0 : 0 < p) (hp1 : p < 1) (h0 : (0 : E) ∈ pConvexHull p A)
    (hx : x ∈ pConvexHull p A) :
    ∃ (t : Finset E) (w : E → ℝ), (t : Set E) ⊆ A ∧ AffineIndependent ℝ ((↑) : t → E) ∧
      (∀ a ∈ t, 0 < w a) ∧ ∑ a ∈ t, w a ^ p = 1 ∧ ∑ a ∈ t, w a • a = x := by
  classical
  obtain ⟨t₁, l, hA₁, hl, hl', -, hs, hlx⟩ := (mem_pConvexHull_iff hp0 hp1).1 hx
  obtain ⟨t₂, c, hA₂, hc, hc', ⟨i, hi⟩, -, hc0⟩ := (mem_pConvexHull_iff hp0 hp1).1 h0
  have hz : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp0.ne'
  set T := t₁ ∪ t₂ with hT
  have hit : i ∈ T := Finset.mem_union_right _ (by by_contra h; exact hi.ne' (hc' i h))
  have e1 : ∑ i : T, l i • (i : E) = x := by
    rw [Finset.sum_coe_sort T fun i => l i • i, ← hlx]
    exact (Finset.sum_subset Finset.subset_union_left fun i _ h => by rw [hl' i h, zero_smul]).symm
  have e2 : ∑ i : T, l i ^ p ≤ 1 := by
    rw [Finset.sum_coe_sort T fun i => l i ^ p]
    refine le_of_eq_of_le ?_ hs
    exact (Finset.sum_subset Finset.subset_union_left fun i _ h => by rw [hl' i h, hz]).symm
  have e3 : ∑ i : T, c i • (i : E) = 0 := by
    rw [Finset.sum_coe_sort T fun i => c i • i, ← hc0]
    exact (Finset.sum_subset Finset.subset_union_right fun i _ h => by rw [hc' i h, zero_smul]).symm
  have e4 : 0 < ∑ i : T, c i := by
    rw [Finset.sum_coe_sort T c]
    exact Finset.sum_pos' (fun a _ => hc a) ⟨i, hit, hi⟩
  obtain ⟨m, hm0, hmx, hm1, hmI⟩ := exists_indep (P := fun i : T => (i : E)) hp0 hp1
    (fun i => hl i) e1 e2 (fun i => hc i) e3 e4
  let w : E → ℝ := fun a => if h : a ∈ T then m ⟨a, h⟩ else 0
  have hw : ∀ i : T, w i = m i := fun i => by simp [w]
  have hsub : T.filter (fun a => w a ≠ 0) ⊆ T := Finset.filter_subset _ _
  refine ⟨T.filter fun a => w a ≠ 0, w, fun a ha => ?_, ?_, fun a ha => ?_, ?_, ?_⟩
  · have := hsub ha
    rcases Finset.mem_union.1 this with h | h
    exacts [hA₁ h, hA₂ h]
  · have hr := hmI.affineIndependent.range
    have hset : Set.range (fun i : {i : T | m i ≠ 0} => ((i : T) : E)) =
        ((T.filter fun a => w a ≠ 0 : Finset E) : Set E) := by
      ext a
      simp only [mem_range, Subtype.exists, Finset.coe_filter, mem_ofPred_eq]
      constructor
      · rintro ⟨b, hb, hb', rfl⟩; exact ⟨hb, by rw [hw ⟨b, hb⟩]; exact hb'⟩
      · rintro ⟨ha, ha'⟩; exact ⟨a, ha, by rwa [← hw ⟨a, ha⟩], rfl⟩
    rw [hset] at hr
    exact hr
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    have := hm0 ⟨a, h1⟩
    rw [← hw] at this
    exact lt_of_le_of_ne this (Ne.symm h2)
  · rw [Finset.sum_subset hsub fun a h1 h2 => ?_, ← Finset.sum_coe_sort T fun a => w a ^ p]
    · simpa only [hw] using hm1
    · have : w a = 0 := by by_contra h; exact h2 (Finset.mem_filter.2 ⟨h1, h⟩)
      rw [this, hz]
  · rw [Finset.sum_subset hsub fun a h1 h2 => ?_, ← Finset.sum_coe_sort T fun a => w a • a]
    · simpa only [hw] using hmx
    · have : w a = 0 := by by_contra h; exact h2 (Finset.mem_filter.2 ⟨h1, h⟩)
      rw [this, zero_smul]

/-- **Corollary (the conjecture).** In dimension `n`, at most `n + 1` points are needed. With the converse. -/
theorem mem_pConvexHull_iff_card_le [FiniteDimensional ℝ E] (hp0 : 0 < p) (hp1 : p < 1)
    (h0 : (0 : E) ∈ pConvexHull p A) : x ∈ pConvexHull p A ↔
    ∃ (t : Finset E) (w : E → ℝ), (t : Set E) ⊆ A ∧ t.card ≤ Module.finrank ℝ E + 1 ∧
      (∀ a ∈ t, 0 < w a) ∧ ∑ a ∈ t, w a ^ p = 1 ∧ ∑ a ∈ t, w a • a = x := by
  constructor
  · intro hx
    obtain ⟨t, w, htA, hI, hw, hs, hsum⟩ := exists_affineIndependent hp0 hp1 h0 hx
    refine ⟨t, w, htA, ?_, hw, hs, hsum⟩
    have h1 := hI.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → E)))
    rw [Fintype.card_coe] at h1
    omega
  · rintro ⟨t, w, htA, -, hw, hs, rfl⟩
    exact isPConvex_pConvexHull.sum_mem hp0 t w (fun a ha => subset_pConvexHull (htA ha))
      (fun a ha => (hw a ha).le) hs

end hull

/-! ## 3. The number n + 1 cannot be replaced by a smaller one, and the condition on 0 is needed -/

section examples
variable {p : ℝ}

/-- **Sharpness.** In `ℝⁿ` let `A` consist of the unit vectors and the vector `(-1, …, -1)`. Then 0 lies in
the hull, and it is not a `p`-convex combination of fewer than `n + 1` points of `A`. -/
theorem sharp (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    let A : Set (Fin n → ℝ) := insert (-1) (Set.range fun i => Pi.single i 1)
    (0 : Fin n → ℝ) ∈ pConvexHull p A ∧
      ∀ (t : Finset (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ), (t : Set (Fin n → ℝ)) ⊆ A →
        (∀ a ∈ t, 0 ≤ w a) → ∑ a ∈ t, w a ^ p = 1 → ∑ a ∈ t, w a • a = 0 → n + 1 ≤ t.card := by
  classical
  intro A
  have hinj : Function.Injective fun i : Fin n => (Pi.single i 1 : Fin n → ℝ) := fun i j h => by
    by_contra hij
    have := congrFun h i
    simp [Pi.single_eq_of_ne hij] at this
  have hnot : (-1 : Fin n → ℝ) ∉ Finset.univ.image fun i : Fin n => (Pi.single i 1 : Fin n → ℝ) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h
    have := congrFun h i
    simp at this
    norm_num at this
  constructor
  · rw [zero_mem_pConvexHull_iff hp0 hp1]
    have hN : (0 : ℝ) < n + 1 := by positivity
    have h1 := (convex_convexHull ℝ A).sum_mem (t := Finset.univ) (w := fun _ : Option (Fin n) =>
      1 / (n + 1 : ℝ)) (z := fun o => o.elim (-1) fun i => Pi.single i 1) (fun _ _ => by positivity)
      (by simp [hN.ne']) (fun o _ => subset_convexHull ℝ A (by
        rcases o with _ | i
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ ⟨i, rfl⟩))
    convert h1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  · intro t w htA hw hs h0
    have hex : ∃ a ∈ t, 0 < w a := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero fun a ha => by
        rw [le_antisymm (h a ha) (hw a ha), Real.zero_rpow hp0.ne']] at hs
      norm_num at hs
    have hco : ∀ i, ∑ a ∈ t, w a * a i = 0 := fun i => by simpa using congrFun h0 i
    -- the point (-1, …, -1) is used
    have hm : -1 ∈ t ∧ 0 < w (-1) := by
      by_contra h
      have hterm : ∀ i, ∀ a ∈ t, 0 ≤ w a * a i := fun i a ha => by
        rcases htA ha with rfl | ⟨j, rfl⟩
        · have : w (-1) = 0 := le_antisymm (not_lt.1 fun h' => h ⟨ha, h'⟩) (hw _ ha)
          simp [this]
        · refine mul_nonneg (hw _ ha) ?_
          by_cases hij : i = j
          · subst hij; simp
          · simp [Pi.single_eq_of_ne hij]
      obtain ⟨a, ha, hwa⟩ := hex
      rcases htA ha with rfl | ⟨j, rfl⟩
      · exact h ⟨ha, hwa⟩
      · have := (Finset.sum_eq_zero_iff_of_nonneg (hterm j)).1 (hco j) _ ha
        simp at this
        exact hwa.ne' this
    -- so every unit vector is used
    have hall : ∀ i : Fin n, (Pi.single i 1 : Fin n → ℝ) ∈ t := fun i => by
      by_contra h
      have hneg : ∑ a ∈ t, w a * a i < 0 := by
        refine Finset.sum_neg' (fun a ha => ?_) ⟨-1, hm.1, by simpa using hm.2⟩
        rcases htA ha with rfl | ⟨j, rfl⟩
        · simpa using hw _ ha
        · have : i ≠ j := fun hij => h (hij ▸ ha)
          simp [Pi.single_eq_of_ne this]
      exact hneg.ne (hco i)
    have hsub : insert (-1) (Finset.univ.image fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) ⊆ t := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha
      rcases ha with rfl | ⟨i, rfl⟩
      exacts [hm.1, hall i]
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin] at this

/-- **Without 0 there is no bound.** If a linear function is at least `δ > 0` on `A`, then for every `m`
some point of the hull is no `p`-convex combination of `m` or fewer different points of `A`. -/
theorem no_bound {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E} (hp0 : 0 < p) (hp1 : p < 1)
    (φ : E →ₗ[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) (hφ : ∀ a ∈ A, δ ≤ φ a) (hA : A.Nonempty) (m : ℕ) :
    ∃ x ∈ pConvexHull p A, ∀ (t : Finset E) (w : E → ℝ), (t : Set E) ⊆ A → (∀ a ∈ t, 0 ≤ w a) →
      ∑ a ∈ t, w a ^ p = 1 → ∑ a ∈ t, w a • a = x → m < t.card := by
  obtain ⟨b, hb⟩ := hA
  have hb0 : 0 < φ b := hδ.trans_le (hφ b hb)
  set q : ℝ := (1 / (m + 1 : ℝ)) ^ (1 / p) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := Real.rpow_le_one (by positivity)
    (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by positivity)
  have hqp : q ^ p = 1 / (m + 1 : ℝ) := by
    rw [hq, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hs0 : 0 < q * δ / (2 * φ b) := by positivity
  have hs1 : q * δ / (2 * φ b) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [hφ b hb]
  refine ⟨(q * δ / (2 * φ b)) • b,
    isPConvex_pConvexHull.smul_mem hp0 hp1 (subset_pConvexHull hb) hs0 hs1, ?_⟩
  intro t w htA hw hs hx
  by_contra hcard
  -- one coefficient is at least q
  have hex : ∃ a ∈ t, q < w a := by
    by_contra h
    push Not at h
    have h1 : ∑ a ∈ t, w a ^ p ≤ ∑ a ∈ t, 1 / (m + 1 : ℝ) := Finset.sum_le_sum fun a ha => by
      rw [← hqp]; exact Real.rpow_le_rpow (hw a ha) (h a ha) hp0.le
    rw [hs, Finset.sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity)] at h1
    have : (t.card : ℝ) ≤ m := by exact_mod_cast not_lt.1 hcard
    linarith
  obtain ⟨a, ha, hqa⟩ := hex
  have h1 : φ (∑ a ∈ t, w a • a) = ∑ a ∈ t, w a * φ a := by simp
  have h2 : w a * φ a ≤ ∑ a ∈ t, w a * φ a := Finset.single_le_sum
    (f := fun a => w a * φ a) (fun c hc => mul_nonneg (hw c hc) (hδ.le.trans (hφ c (htA hc)))) ha
  rw [← h1, hx, map_smul, smul_eq_mul] at h2
  have h3 : q * δ / (2 * φ b) * φ b = q * δ / 2 := by field_simp
  have h4 : q * δ < w a * φ a := mul_lt_mul hqa (hφ a (htA ha)) hδ (hw a ha)
  nlinarith [mul_pos hq0 hδ]

/-- With `k` or fewer coefficients and `∑ w ^ p = 1`, the sum of the coefficients is at least
`k ^ (1 - 1 / p)`. -/
lemma sum_ge (hp0 : 0 < p) (hp1 : p < 1) {ι : Type*} {t : Finset ι} {w : ι → ℝ}
    (hw : ∀ a ∈ t, 0 ≤ w a) (hs : ∑ a ∈ t, w a ^ p = 1) {k : ℕ} (hk : t.card ≤ k) :
    (k : ℝ) ^ (1 - 1 / p) ≤ ∑ a ∈ t, w a := by
  have hc0 : (0 : ℝ) < t.card := by
    rw [Nat.cast_pos, Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h] at hs
    simp at hs
  have h1 := Real.rpow_arith_mean_le_arith_mean_rpow t (fun _ => 1 / (t.card : ℝ)) (fun a => w a ^ p)
    (fun _ _ => by positivity) (by simp [hc0.ne']) (fun a ha => Real.rpow_nonneg (hw a ha) p)
    ((one_le_div hp0).2 hp1.le)
  rw [← Finset.mul_sum, ← Finset.mul_sum, hs, mul_one, Finset.sum_congr rfl fun a ha => by
    rw [← Real.rpow_mul (hw a ha), mul_one_div_cancel hp0.ne', Real.rpow_one]] at h1
  have h2 : (t.card : ℝ) ^ (1 - 1 / p) ≤ ∑ a ∈ t, w a := by
    rw [Real.rpow_sub hc0, Real.rpow_one, div_eq_mul_inv, ← Real.inv_rpow hc0.le, ← one_div]
    calc (t.card : ℝ) * (1 / t.card) ^ (1 / p) ≤ t.card * (1 / t.card * ∑ a ∈ t, w a) := by gcongr
      _ = ∑ a ∈ t, w a := by field_simp
  refine le_trans ?_ h2
  exact Real.rpow_le_rpow_of_nonpos hc0 (by exact_mod_cast hk)
    (by linarith [(one_lt_div hp0).2 hp1])

/-- **Without 0, all points can be needed, already on the line.** For every `m ≥ 1` there are `m + 1`
positive numbers and a `p`-convex combination of all of them that is no `p`-convex combination of
fewer of them. -/
theorem all_needed (hp0 : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 0 < m) :
    ∃ A : Finset ℝ, A.card = m + 1 ∧ (∀ a ∈ A, 0 < a) ∧ ∃ v : ℝ → ℝ, (∀ a ∈ A, 0 < v a) ∧
      ∑ a ∈ A, v a ^ p = 1 ∧ ∀ (t : Finset ℝ) (w : ℝ → ℝ), t ⊆ A → (∀ a ∈ t, 0 ≤ w a) →
        ∑ a ∈ t, w a ^ p = 1 → ∑ a ∈ t, w a • a = ∑ a ∈ A, v a • a → t = A := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : ((m + 1 : ℕ) : ℝ) ^ (1 - 1 / p) < (m : ℝ) ^ (1 - 1 / p) :=
    Real.rpow_lt_rpow_of_neg hm' (by push_cast; linarith) (by linarith [(one_lt_div hp0).2 hp1])
  set u := ((m + 1 : ℕ) : ℝ) ^ (1 - 1 / p) with hu
  set z := (m : ℝ) ^ (1 - 1 / p) with hz
  have hu0 : 0 < u := by positivity
  set ε := (z - u) / (2 * u * m) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hεu : u * (1 + ε * m) < z := by
    have : u * (ε * m) = (z - u) / 2 := by rw [hε]; field_simp
    nlinarith
  have hinj : Function.Injective fun j : ℕ => 1 + ε * (j : ℝ) := fun i j h => by
    have : ε * (i : ℝ) = ε * j := by simpa using h
    exact_mod_cast mul_left_cancel₀ hε0.ne' this
  let A : Finset ℝ := (Finset.range (m + 1)).image fun j : ℕ => 1 + ε * (j : ℝ)
  have hcard : A.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hA1 : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 1 + ε * m := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    have : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact ⟨by simp only [le_add_iff_nonneg_right]; positivity, by gcongr⟩
  have hM : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  refine ⟨A, hcard, fun a ha => by linarith [(hA1 a ha).1], fun _ => (1 / ((m + 1 : ℕ) : ℝ)) ^ (1 / p),
    fun _ _ => by positivity, ?_, ?_⟩
  · rw [Finset.sum_const, hcard, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne',
      Real.rpow_one, nsmul_eq_mul, mul_one_div_cancel hM.ne']
  intro t w ht hw hs hx
  refine Finset.eq_of_subset_of_card_le ht ?_
  by_contra hc
  rw [hcard, not_le] at hc
  have h1 := sum_ge hp0 hp1 hw hs (Nat.lt_succ_iff.1 hc)
  have h2 : ∑ a ∈ t, w a ≤ ∑ a ∈ t, w a • a := Finset.sum_le_sum fun a ha => by
    have := (hA1 a (ht ha)).1
    have := hw a ha
    rw [smul_eq_mul]; nlinarith
  have h3 : ∑ a ∈ A, (1 / ((m + 1 : ℕ) : ℝ)) ^ (1 / p) • a ≤ u * (1 + ε * m) := by
    calc _ ≤ ∑ a ∈ A, (1 / ((m + 1 : ℕ) : ℝ)) ^ (1 / p) * (1 + ε * m) := Finset.sum_le_sum fun a ha => by
          rw [smul_eq_mul]
          have := (hA1 a ha).2
          gcongr
      _ = u * (1 + ε * m) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc, hu, Real.rpow_sub hM, Real.rpow_one,
            Real.div_rpow zero_le_one hM.le, Real.one_rpow, mul_one_div]
  rw [← hx] at h3
  linarith

end examples
end PConvexHull

#print axioms PConvexHull.mem_pConvexHull_iff
#print axioms PConvexHull.zero_mem_pConvexHull_iff
#print axioms PConvexHull.exists_affineIndependent
#print axioms PConvexHull.mem_pConvexHull_iff_card_le
#print axioms PConvexHull.sharp
#print axioms PConvexHull.no_bound
#print axioms PConvexHull.all_needed
