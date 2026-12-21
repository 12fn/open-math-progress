import Dissect
import Index
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
namespace Cel
open Set MeasureTheory Matrix
open scoped Pointwise
variable {J : Type} [Fintype J] [DecidableEq J]
abbrev V (J : Type) := J → ℝ

-- Polarization in coordinate Lebesgue measure, BKK normalization.
def mv (S : J → Set (V J)) : ℝ :=
  ∑ t ∈ (Finset.univ : Finset J).powerset,
    (-1:ℝ)^(Fintype.card J - t.card) * volume.real (∑ j ∈ t, convexHull ℝ (S j))

def flat (P : J → Set (V J × ℝ)) := fun j => Prod.fst '' P j

omit [DecidableEq J] in
lemma mv_dissect {P : J → Set (V J × ℝ)} (h : ∀ j, (P j).Finite)
    {W : Finset (V J →ₗ[ℝ] ℝ)} (hw : ∀ u, ∃ v ∈ W, face P u = face P v) :
    mv (flat P) = ∑ u ∈ W, mv (flat (face P u)) := by
  unfold mv
  rw [Finset.sum_comm (s:=W)]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum]
  exact congrArg _ (dissect volume h W hw t)

lemma mv_single {S : J → Set (V J)} (i : J) (p : V J) (h : S i = {p}) : mv S = 0 := by
  let U := (Finset.univ : Finset J).erase i
  have ni : i ∉ U := Finset.notMem_erase _ _
  have e : (Finset.univ : Finset J) = insert i U := (Finset.insert_erase (Finset.mem_univ i)).symm
  unfold mv
  rw [e,Finset.sum_powerset_insert ni,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  have sub := Finset.mem_powerset.mp ht
  have out : i ∉ t := fun l => ni (sub l)
  have lt : t.card < Fintype.card J := by
    rw [← Finset.card_univ,e,Finset.card_insert_of_notMem ni]
    exact Nat.lt_succ_of_le (Finset.card_le_card sub)
  rw [Finset.card_insert_of_notMem out, Finset.sum_insert out, h,convexHull_singleton,
    Set.singleton_add,Set.image_add_left,measureReal_def,measureReal_def,measure_preimage_add,
    show Fintype.card J - t.card = Fintype.card J - (t.card+1) + 1 by omega,pow_succ]
  ring

lemma sum_segments (a b : J → V J) :
    (∑ i, segment ℝ (a i) (b i)) =
      (fun z => (∑ i, a i) + z) ''
        (toLin' (Matrix.of (fun i => b i - a i))ᵀ '' Icc (0 : V J) 1) := by
  have ev (x : V J) :
      toLin' (Matrix.of (fun i => b i - a i))ᵀ x = ∑ i, x i • (b i - a i) := by
    funext j
    rw [toLin'_apply, mulVec, dotProduct, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm]
  ext p
  rw [Set.mem_finsetSum]
  constructor
  · rintro ⟨g,hg,rfl⟩
    have ex (i : J) : ∃ θ ∈ Icc (0:ℝ) 1, a i + θ • (b i-a i) = g i := by
      have u := hg (Finset.mem_univ i)
      rwa [segment_eq_image'] at u
    choose x hx he using ex
    refine ⟨_,⟨x,⟨fun i => (hx i).1,fun i => (hx i).2⟩,rfl⟩,?_⟩
    dsimp only
    rw [ev,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => he i
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨fun i => a i+x i • (b i-a i),fun {i} _ => ?_,?_⟩
    · rw [segment_eq_image']; exact ⟨x i,⟨hx.1 i,hx.2 i⟩,rfl⟩
    rw [ev,Finset.sum_add_distrib]

lemma vol_segments (a b : J → V J) :
    volume.real (∑ i, segment ℝ (a i) (b i)) =
      |(Matrix.of (fun i => b i - a i)).det| := by
  rw [sum_segments,measureReal_def,Set.image_add_left,measure_preimage_add,
    Measure.addHaar_image_linearMap,LinearMap.det_toLin',det_transpose,
    Real.volume_Icc_pi]
  simp

lemma mv_edges {S : J → Set (V J)} (a b : J → V J) (h : ∀ j, S j = {a j,b j}) :
    mv S = |(Matrix.of (fun i => b i - a i)).det| := by
  unfold mv
  simp_rw [h,convexHull_pair]
  rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · simp [vol_segments]
  intro t _ ne
  let f := fun i => if i ∈ t then (1:ℝ) else 0
  obtain ⟨i,hi⟩ : ∃ i, i ∉ t := by
    by_contra! h
    exact ne (Finset.eq_univ_of_forall h)
  let c := fun j => if j ∈ t then a j else 0
  let d := fun j => if j ∈ t then b j else 0
  have e : (∑ j ∈ t, segment ℝ (a j) (b j)) = ∑ j, segment ℝ (c j) (d j) := by
    rw [← Finset.sum_subset (Finset.subset_univ t) (f:=fun j => segment ℝ (c j) (d j))]
    · exact Finset.sum_congr rfl fun j hj => by simp [c,d,hj]
    · intro j _ hj
      simp [c,d,hj]; rfl
  have mat : (Matrix.of fun j => d j - c j) =
      Matrix.of (fun j k => f j * (Matrix.of fun l => b l-a l) j k) := by
    ext j k
    by_cases hj : j ∈ t <;> simp [c,d,hj,f]
  rw [e,vol_segments,mat,Matrix.det_mul_column,
    Finset.prod_eq_zero (Finset.mem_univ i) (show f i = 0 by simp [f,hi])]
  simp

end Cel
