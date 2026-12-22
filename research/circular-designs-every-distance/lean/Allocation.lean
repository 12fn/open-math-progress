import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

open Finset
namespace Allocation

variable {I F V : Type*} [Field F] [AddCommGroup V] [Module F V]

-- Avoid a finite family of proper affine equations in the displacement
-- variables. The vector space may itself be a product of many planes.
theorem avoid [Fintype F] (s : Finset I) (f : I → V →ₗ[F] F) (b : I → F)
    (hn : ∀ i ∈ s, f i ≠ 0) (bound : #s < Fintype.card F) :
    ∃ x : V, ∀ i ∈ s, f i x ≠ b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x,hx⟩ := ih (fun i hi => hn i (mem_insert_of_mem hi))
      ((card_lt_card (ssubset_insert ha)).trans bound)
    have hy : ∃ y, f a y ≠ 0 := by
      by_contra! he
      exact hn a (mem_insert_self _ _) (LinearMap.ext he)
    obtain ⟨y,hy⟩ := hy
    let bad := fun i : ↥(insert a s) => (b i.val - f i.val x) / f i.val y
    have no : ¬ Function.Surjective bad := by
      intro h
      exact bound.not_ge (by simpa using Fintype.card_le_of_surjective bad h)
    unfold Function.Surjective at no
    push Not at no
    obtain ⟨t,ht⟩ := no
    refine ⟨x + t • y, ?_⟩
    intro i hi eq
    rw [map_add,map_smul,smul_eq_mul] at eq
    by_cases h : f i y = 0
    · have his : i ∈ s := (mem_insert.mp hi).resolve_left (by rintro rfl; contradiction)
      exact hx i his (by simpa [h] using eq)
    · apply ht ⟨i,hi⟩
      exact (div_eq_iff h).mpr (by rw [← eq, add_comm, add_sub_cancel_right])

-- Compare two height formulas per test. They may depend on overlapping
-- variables, but their linear parts must differ within each test.
theorem simultaneous [Fintype F] (s : Finset I) (l r : I → V →ₗ[F] F) (a b : I → F)
    (proper : ∀ i ∈ s, l i ≠ r i) (bound : #s < Fintype.card F) :
    ∃ x : V, ∀ i ∈ s, a i + l i x ≠ b i + r i x := by
  obtain ⟨x,hx⟩ := avoid s (fun i => l i - r i) (fun i => b i - a i)
    (fun i hi => sub_ne_zero.mpr (proper i hi)) bound
  refine ⟨x,fun i hi he => hx i hi ?_⟩
  rw [LinearMap.sub_apply, sub_eq_sub_iff_add_eq_add, add_comm, he]

def slot (i : I) (f : V →ₗ[F] F) : (I → V) →ₗ[F] F := f.comp (LinearMap.proj i)

theorem slot_nonzero (i : I) (f : V →ₗ[F] F) (hf : f ≠ 0) : slot i f ≠ 0 := by
  intro heq
  exact hf (LinearMap.ext (fun v => LinearMap.congr_fun heq (fun _ => v)))

-- Each slot may itself be a whole prototype, or a single displacement
-- after changing coordinates from (A,B,C,D) to (A,B-A,C-A,D-A).
theorem slot_unique (i j : I) (f g : V →ₗ[F] F) (hf : f ≠ 0)
    (heq : slot i f = slot j g) : i = j ∧ f = g := by
  classical
  constructor
  · by_contra hij
    apply hf
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun heq (fun k => if k = i then v else 0)
    simpa [slot,Ne.symm hij] using h
  · exact LinearMap.ext (fun v => LinearMap.congr_fun heq (fun _ => v))

-- Corrective heights include the nonzero base height in addition to a
-- projected offset on another coordinate.
theorem shifted_nonzero (i j : I) (f g : V →ₗ[F] F) (hf : f ≠ 0)
    (hij : i ≠ j) : slot i f + slot j g ≠ 0 := by
  classical
  intro e
  apply hf
  apply LinearMap.ext
  intro v
  have h := LinearMap.congr_fun e (fun k => if k = i then v else 0)
  simpa [slot,hij.symm] using h

-- Distinct prototype heights imply injectivity on the union of ALL
-- horizontal translates, including subsets determined by the lists.
theorem translates {X Y : Type*} [AddGroup X] (z : I → X × Y)
    (height : Function.Injective (fun i => (z i).2)) :
    Function.Injective (fun ix : I × X => ((z ix.1).1 + ix.2, (z ix.1).2)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have hy := congrArg Prod.snd h
  have e : i = j := height hy
  subst j
  have : x = y := add_left_cancel (congrArg Prod.fst h : (z i).1 + x = (z i).1 + y)
  rw [this]

#print axioms avoid
#print axioms simultaneous
#print axioms slot_nonzero
#print axioms slot_unique
#print axioms shifted_nonzero
#print axioms translates
end Allocation
