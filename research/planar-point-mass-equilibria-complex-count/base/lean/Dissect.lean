import Lower

noncomputable section
namespace Cel
open Set MeasureTheory
open scoped Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I]

def proj (P : I → Set (E × ℝ)) (t : Finset I) : Set E :=
  ∑ i ∈ t, convexHull ℝ (Prod.fst '' P i)
def face (P : I → Set (E × ℝ)) (u : E →ₗ[ℝ] ℝ) := fun i => low u (P i)
def lifted (P : I → Set (E × ℝ)) (t : Finset I) := ∑ i ∈ t, convexHull ℝ (P i)

omit [Fintype I] in
lemma proj_lifted (P : I → Set (E × ℝ)) (t : Finset I) :
    proj P t = Prod.fst '' lifted P t := by
  let f := LinearMap.fst ℝ E ℝ
  change ∑ i ∈ t, convexHull ℝ (f '' P i) = f '' ∑ i ∈ t, convexHull ℝ (P i)
  rw [Set.image_finsetSum]
  simp_rw [LinearMap.image_convexHull]

omit [Fintype I] in
lemma lifted_face (P : I → Set (E × ℝ)) (u : E →ₗ[ℝ] ℝ) (t : Finset I) :
    lifted (face P u) t = low u (lifted P t) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [lifted,low_zero]
  | @insert i t e ih =>
    unfold lifted at *
    rw [Finset.sum_insert e, Finset.sum_insert e, low_add, low_hull,ih]; rfl

omit [Fintype I] in
lemma lift_cv (P : I → Set (E × ℝ)) (t : Finset I) : Convex ℝ (lifted P t) := by
  classical
  unfold lifted
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact (convex_singleton (𝕜:=ℝ) (0 : E × ℝ))
  | @insert i t e ih => rw [Finset.sum_insert e]; exact (convex_convexHull _ _).add ih

omit [Fintype I] in
lemma lift_cp {P : I → Set (E × ℝ)} (h : ∀ i, (P i).Finite) (t : Finset I) :
    IsCompact (lifted P t) := by
  classical
  unfold lifted
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t e ih => rw [Finset.sum_insert e]; exact ((h i).isCompact_convexHull ℝ).add ih

omit [Fintype I] in
lemma proj_cv (P : I → Set (E × ℝ)) (t : Finset I) : Convex ℝ (proj P t) := by
  rw [proj_lifted]; exact (lift_cv P t).linear_image (LinearMap.fst ℝ E ℝ)

omit [Fintype I] in
lemma proj_cp {P : I → Set (E × ℝ)} (h : ∀ i, (P i).Finite) (t : Finset I) :
    IsCompact (proj P t) := by
  rw [proj_lifted]; exact (lift_cp h t).image continuous_fst

lemma representatives {P : I → Set (E × ℝ)} (h : ∀ i, (P i).Finite) :
    ∃ W : Finset (E →ₗ[ℝ] ℝ), ∀ u, ∃ v ∈ W, face P u = face P v := by
  classical
  let F := (i : I) → {s : Set (E × ℝ) // s ⊆ P i}
  have inst (i : I) : Finite {s : Set (E × ℝ) // s ⊆ P i} := (h i).powerset.to_subtype
  let f : (E →ₗ[ℝ] ℝ) → F := fun u i => ⟨low u (P i),fun _ e => e.1⟩
  let g := Function.invFun f
  obtain ⟨W,w⟩ := (Set.finite_range g).exists_finset
  refine ⟨W,fun u => ⟨g (f u),(w _).mpr ⟨f u,rfl⟩,?_⟩⟩
  exact funext fun i => congrArg Subtype.val (congrFun
    (Function.invFun_eq (f:=f) (show ∃ a, f a = f u from ⟨u,rfl⟩)).symm i)

lemma overlap {A : Set (E × ℝ)} {u v : E →ₗ[ℝ] ℝ} (ne : u ≠ v) :
    (Prod.fst '' low u A) ∩ (Prod.fst '' low v A) ⊆ frontier (Prod.fst '' low u A) := by
  rintro x ⟨hx,hv⟩
  refine ⟨subset_closure hx,fun m => ?_⟩
  obtain ⟨y,hy,l⟩ := higher (sub_ne_zero.mpr ne) m
  obtain ⟨p,⟨pA,pu⟩,rfl⟩ := hx
  obtain ⟨q,⟨qA,qv⟩,eq⟩ := hv
  obtain ⟨z,⟨zA,zu⟩,rfl⟩ := hy
  have a := zu p pA
  have b := qv z zA
  have c := pu q qA
  simp only [cost_eval,eq,LinearMap.sub_apply] at a b c l
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [Fintype I] in
theorem dissect (μ : Measure E) [μ.IsAddHaarMeasure]
    {P : I → Set (E × ℝ)} (h : ∀ i, (P i).Finite)
    (W : Finset (E →ₗ[ℝ] ℝ)) (hw : ∀ u, ∃ v ∈ W, face P u = face P v) (t : Finset I) :
    μ.real (proj P t) = ∑ u ∈ W, μ.real (proj (face P u) t) := by
  let B := fun u => proj (face P u) t
  have cp (u) : IsCompact (B u) :=
    proj_cp (fun i => (h i).subset (fun _ e => e.1)) _
  have cover : interior (proj P t) ⊆ ⋃ u ∈ W, B u := by
    rw [proj_lifted]
    intro x hx
    obtain ⟨u,hu⟩ := support_below (lift_cv P t) (lift_cp h t) hx
    obtain ⟨v,hv,e⟩ := hw u
    refine mem_iUnion₂.mpr ⟨v,hv,?_⟩
    unfold B
    rwa [← e,proj_lifted,lifted_face]
  have incl : (⋃ u ∈ W, B u) ⊆ proj P t := by
    intro x hx
    obtain ⟨u,_,hu⟩ := mem_iUnion₂.mp hx
    unfold B at hu
    rw [proj_lifted,lifted_face] at hu
    rw [proj_lifted]
    exact Set.image_mono (show low u (lifted P t) ⊆ lifted P t from fun _ e => e.1) hu
  have ae : proj P t =ᵐ[μ] ⋃ u ∈ W, B u := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null ?_ ((proj_cv P t).addHaar_frontier μ),by
      rw [sdiff_eq_empty.mpr incl,measure_empty]⟩
    exact fun x h => ⟨subset_closure h.1,fun m => h.2 (cover m)⟩
  rw [measureReal_congr ae]
  refine measureReal_biUnion_finset₀ ?_ (fun u _ => (cp u).measurableSet.nullMeasurableSet)
    (fun u _ => (cp u).measure_lt_top.ne)
  intro u _ v _ ne
  apply measure_mono_null _ ((proj_cv (face P u) t).addHaar_frontier μ)
  change B u ∩ B v ⊆ frontier (B u)
  simp only [B,proj_lifted,lifted_face]
  exact overlap ne

end Cel
