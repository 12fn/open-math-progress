import Fibre
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Strict volume loss on the cyclic star. Axes are Option J, with
none denoting the distinguished (vertical) coordinate. -/
namespace Extremal.Star
open MeasureTheory Set
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Point (J : Type) := Option (Option J × Bool)

def unitBase : Option J → (J → ℝ)
  | none => 0
  | some i => Pi.single i 1

def height : Option J → ℝ
  | none => 1
  | some _ => 0

variable (p : Equiv.Perm (Option J))

/-- Centre, inner vertices and outer vertices. -/
def base : Point J → (J → ℝ)
  | none => 0
  | some (i,false) => unitBase i
  | some (i,true) => unitBase (p i) - unitBase i

/-- Suppress only the outer edge of the distinguished colour. -/
def inner : Point J → ℝ
  | none => 0
  | some (i,false) => height i
  | some (i,true) => height (p i)

/-- Suppress only the inner edge of the distinguished colour. -/
def outer : Point J → ℝ
  | none => 0
  | some (_,false) => 0
  | some (i,true) => -height i

def full : Set ((J → ℝ) × ℝ) := liftHull (base p) (inner p + outer)

private theorem span : (interior (full p)).Nonempty := by
  let S := affineSpan ℝ (full p)
  have vertices (i : Point J) : (base p i, (inner p i + outer i)) ∈ S :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ _ ⟨i,rfl⟩)
  have zero : (0 : (J → ℝ) × ℝ) ∈ S := by
    change ((0,0) : (J → ℝ) × ℝ) ∈ S
    simpa [base,inner,outer] using vertices none
  have vert (i : Option J) : (unitBase i,height i) ∈ S.direction := by
    have h := AffineSubspace.vsub_mem_direction (vertices (some (i,false))) zero
    simpa [base,inner,outer] using h
  have top : S.direction = ⊤ := by
    apply top_unique
    rintro ⟨x,y⟩ _
    have h (i : J) : (Pi.single i (x i), (0 : ℝ)) ∈ S.direction := by
      have a := S.direction.smul_mem (x i) (vert (some i))
      simpa [unitBase,height,Prod.smul_mk,← Pi.single_smul] using a
    have total : (∑ i, ((Pi.single i (x i) : J → ℝ), (0 : ℝ))) ∈ S.direction :=
      S.direction.sum_mem (fun i _ => h i)
    have eq : (∑ i, ((Pi.single i (x i) : J → ℝ), (0 : ℝ))) = (x,0) := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact Finset.univ_sum_single x
      · simp [Prod.snd_sum]
    rw [eq] at total
    have last := S.direction.smul_mem y (vert none)
    simpa [unitBase,height,Prod.smul_mk] using S.direction.add_mem total last
  have cvx : Convex ℝ (full p) := convex_convexHull ℝ _
  exact cvx.interior_nonempty_iff_affineSpan_eq_top.mpr
    ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0,zero⟩).mp top)

private theorem no_negative {t : ℝ} (ht : t < 0) : (0,t) ∉ full p := by
  let f : (J → ℝ) × ℝ → ℝ := fun z => (∑ j, z.1 j) + z.2
  have lin : IsLinearMap ℝ f := by
    constructor
    · intro a b
      simp only [f,Prod.fst_add,Pi.add_apply,Finset.sum_add_distrib,Prod.snd_add]
      ring
    · intro r a
      simp [f,Finset.mul_sum,mul_add]
  have unit (i : Option J) : (∑ j, unitBase i j) + height i = 1 := by
    cases i <;> simp [unitBase,height,Pi.single_apply]
  have sub : full p ⊆ {z | 0 ≤ f z} := by
    refine convexHull_min ?_ (convex_halfSpace_ge lin 0)
    rintro _ ⟨i,rfl⟩
    change 0 ≤ (∑ j, base p i j) + (inner p i + outer i)
    rcases i with _ | ⟨i,_|_⟩
    · simp [base,inner,outer]
    · simp [base,inner,outer,unit]
    · simp only [base,Pi.sub_apply,Finset.sum_sub_distrib,inner,outer]
      linarith [unit (p i), unit i]
  intro h
  have h' := sub h
  exact ht.not_ge (by simpa [f] using h')

/-- The outer vertices of the second lift average to a point strictly
below the sum-zero hyperplane. Their base vectors telescope. -/
private theorem missing :
    ∃ t : ℝ, t < 0 ∧ (0,t) ∈ join (base p) (inner p) outer := by
  let z : Option J → (J → ℝ) × ℝ := fun i => (unitBase (p i) - unitBase i, -height i)
  let n : ℝ := Fintype.card (Option J)
  have hn : 0 < n := by
    unfold n
    exact_mod_cast (Fintype.card_pos (α := Option J))
  have hz (i : Option J) : z i ∈ liftHull (base p) outer :=
    subset_convexHull ℝ _ ⟨some (i,true),rfl⟩
  have cvx : Convex ℝ (liftHull (base p) outer) := convex_convexHull ℝ _
  have pos : 0 < ∑ _i : Option J, (1:ℝ) := by simpa [n] using hn
  have cm := cvx.centerMass_mem (fun _ _ => zero_le_one) pos (fun i _ => hz i)
  have tot : ∑ i, z i = (0,-1) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      simp only [z,Finset.sum_sub_distrib,Equiv.sum_comp p unitBase,sub_self]
    · rw [Prod.snd_sum]
      simp [z,Fintype.sum_option,height]
  have v : (0,-n⁻¹) ∈ liftHull (base p) outer := by
    simpa [Finset.centerMass,tot,n,Prod.smul_mk] using cm
  refine ⟨-n⁻¹, neg_neg_of_pos (inv_pos.mpr hn), 0,-n⁻¹,?_,v,?_⟩

  · exact subset_convexHull ℝ _ ⟨none,rfl⟩
  · exact (zero_add _).symm

theorem strict (μ : Measure (J → ℝ)) [(μ.prod (volume : Measure ℝ)).IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts (μ.prod (volume : Measure ℝ))] :
    (μ.prod volume) (full p) <
      (μ.prod volume) (liftHull (base p) (inner p)) +
        (μ.prod volume) (liftHull (base p) outer) := by
  obtain ⟨t,ht,h⟩ := missing p
  exact volume_strict μ _ _ _ (span p) _ h (no_negative p ht)

#print axioms strict
end Extremal.Star
