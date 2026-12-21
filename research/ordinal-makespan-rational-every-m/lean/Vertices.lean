import Stabilize
import Mathlib.LinearAlgebra.Dual.Lemmas

open Finset
namespace OrdinalSched
namespace Poly
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
  (A : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ)

def vertex (x : E) : Prop :=
  (∀ j, A j x ≤ b j) ∧ (∀ d : E, (∀ j, A j x = b j → A j d = 0) → d = 0)

theorem finite : {x | vertex A b x}.Finite := by
  apply Set.Finite.of_injOn (f := fun x => {j | A j x = b j})
    (Set.mapsTo_univ _ _) _ (Set.finite_univ)
  intro x hx y _ eq
  apply sub_eq_zero.mp
  apply hx.2
  intro j h
  have k : A j y = b j := Set.ext_iff.mp eq j |>.mp h
  rw [map_sub,h,k,sub_self]

-- Maximize the number of equalities among points no worse than x.
theorem dominates (c : E →ₗ[ℝ] ℝ)
    (bounded : ∀ d : E, d ≠ 0 → ∃ j, 0 < A j d)
    (x : E) (hx : ∀ j, A j x ≤ b j) :
    ∃ y, vertex A b y ∧ c x ≤ c y := by
  classical
  let tight := fun y => univ.filter (fun j => A j y = b j)
  let W := fun (S : Finset ι) => ∃ y, (∀ j, A j y ≤ b j) ∧ c x ≤ c y ∧ tight y = S
  let T := univ.filter W
  obtain ⟨S,hS,maxi⟩ := T.exists_max_image card
    ⟨tight x,mem_filter.mpr ⟨mem_univ _,x,hx,le_rfl,rfl⟩⟩
  obtain ⟨y,hy,cy,rfl⟩ := (mem_filter.mp hS).2
  refine ⟨y,⟨hy,?_⟩,cy⟩
  intro v hv
  by_contra ne
  obtain ⟨d,nd,cd,hd⟩ : ∃ d : E, d ≠ 0 ∧ 0 ≤ c d ∧ ∀ j, A j y = b j → A j d = 0 := by
    rcases le_total 0 (c v) with pos|neg
    · exact ⟨v,ne,pos,hv⟩
    exact ⟨-v,neg_ne_zero.mpr ne,by rwa [map_neg,neg_nonneg],
      fun j h => by rw [map_neg,hv j h,neg_zero]⟩
  obtain ⟨i,hi⟩ := bounded d nd
  let V := univ.filter fun j => 0 < A j d
  obtain ⟨l,hl,least⟩ := V.exists_min_image (fun j => (b j - A j y) / A j d)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have lp := (mem_filter.mp hl).2
  let t := (b l - A l y) / A l d
  have tp : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hy l)) lp.le
  let z := y + t • d
  have eval (j) : A j z = A j y + t * A j d := by simp [z]
  have hz (j) : A j z ≤ b j := by
    rw [eval]
    rcases le_or_gt (A j d) 0 with le|gt
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos tp le)).trans (hy j)
    have : t ≤ (b j - A j y) / A j d := least j (mem_filter.mpr ⟨mem_univ _,gt⟩)
    linarith [(le_div_iff₀ gt).mp this]
  have cz : c x ≤ c z := by
    rw [show z = y + t • d from rfl,map_add,map_smul,smul_eq_mul]
    exact cy.trans (le_add_of_nonneg_right (mul_nonneg tp cd))
  have sub : tight y ⊆ tight z := by
    intro j hj
    have h := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [eval,hd j h,h,mul_zero,add_zero]⟩
  have extra : tight y ⊂ tight z := by
    apply (ssubset_iff_of_subset sub).mpr
    refine ⟨l,mem_filter.mpr ⟨mem_univ _,?_⟩,fun h => lp.ne' (hd _ (mem_filter.mp h).2)⟩
    rw [eval,show t * A l d = b l - A l y from div_mul_cancel₀ _ lp.ne']
    ring
  exact (card_lt_card extra).not_ge
    (maxi (tight z) (mem_filter.mpr ⟨mem_univ _,z,hz,cz,rfl⟩))

end Poly
end OrdinalSched
