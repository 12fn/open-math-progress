import Base
namespace Neural
open Finset
set_option maxHeartbeats 4000000
theorem allGood : ∀ D ∈ opts, B ∪ D ⊆ U ∧ ClosedUnderMeet (B ∪ D) := by
  intro D h
  simp only [opts,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem needed : ∀ D ∈ E.powerset,
    (({0,2} : Finset R) ∈ D ∨ ({0,2,3} : Finset R) ∈ D →
      ({0} : Finset R) ∈ B ∪ D ∧ ({2} : Finset R) ∈ B ∪ D) → D ∈ opts := by
  intro D h k
  have eq : D = E.filter (· ∈ D) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun m => ⟨mem_powerset.mp h m,m⟩, And.right⟩
  rw [eq]
  simp only [mem_union, show ({0} : Finset R) ∉ B by decide +kernel,
    show ({2} : Finset R) ∉ B by decide +kernel, false_or] at k
  simp only [E, filter_insert, filter_singleton]
  split_ifs <;> first | (exfalso; tauto) | decide +kernel

theorem enumerate {S : F} (h : Good S) : ∃ D ∈ opts, B ∪ D = S := by
  have eq := union_sdiff_of_subset h.1
  refine ⟨S \ B,needed _ (mem_powerset.mpr ?_) ?_,eq⟩
  · rw [← diff]
    exact sdiff_subset_sdiff h.2.1 Subset.rfl
  · rw [eq]
    have meet (t : Finset R) (ht : t ∈ S)
        (ha : {0,1} ∩ t = ({0} : Finset R)) (hb : {1,2,4} ∩ t = ({2} : Finset R)) :
        ({0} : Finset R) ∈ S ∧ ({2} : Finset R) ∈ S := by
      rw [← ha, ← hb]
      exact ⟨h.2.2 _ (h.1 (by decide +kernel)) _ ht, h.2.2 _ (h.1 (by decide +kernel)) _ ht⟩
    rintro (p | p) <;> exact meet _ (sdiff_subset p) (by decide +kernel) (by decide +kernel)

def choices (r : ℕ) := opts.filter fun D => (B ∪ D).card - 1 = r
theorem sizes : (choices 5).card = 1 ∧ (choices 6).card = 2 ∧ (choices 7).card = 1 ∧
    (choices 8).card = 2 ∧ (choices 9).card = 1 := by
  decide +kernel
theorem disj : ∀ D ∈ opts, (B ∪ D) \ B = D := by
  intro D h
  simp only [opts,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
end Neural
