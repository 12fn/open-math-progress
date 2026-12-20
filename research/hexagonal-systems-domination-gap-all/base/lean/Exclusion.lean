import Graphs
import Mathlib.Data.Fintype.Card

namespace Hex
open Finset
variable {n m : Nat}

def Contains (H : Graph m) (G : Graph n) : Prop :=
  ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ v w, w ∈ G v → f w ∈ H (f v)

def prune (G : Graph n) (k : Nat) (s : Finset (Fin n)) :=
  s.filter fun v => k ≤ ((G v).toFinset.filter (· ∈ s)).card

def core (G : Graph n) :=
  prune G 2 (prune G 2 (prune G 3 univ))

theorem imageBound {α β : Type} [DecidableEq β] {f : α → β}
    (inj : Function.Injective f) {s : Finset α} {t : Finset β}
    (maps : ∀ v ∈ s, f v ∈ t) : s.card ≤ t.card := by
  have sub : s.image f ⊆ t := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    exact maps v hv
  simpa only [card_image_of_injective s inj] using card_le_card sub

theorem pruneMaps {G : Graph n} {H : Graph m} {f : Fin n → Fin m}
    (inj : Function.Injective f) (edges : ∀ v w, w ∈ G v → f w ∈ H (f v))
    {s : Finset (Fin n)} {t : Finset (Fin m)} (k : Nat)
    (maps : ∀ v ∈ s, f v ∈ t) : ∀ v ∈ prune G k s, f v ∈ prune H k t := by
  intro v hv
  obtain ⟨hs, hcard⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨maps _ hs, hcard.trans (imageBound inj ?_)⟩
  intro w hw
  obtain ⟨he, ht⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨List.mem_toFinset.mpr (edges v w (List.mem_toFinset.mp he)), maps w ht⟩

theorem obstruction {G : Graph n} {H : Graph m} (h : (core H).card < (core G).card) :
    ¬ Contains H G := by
  rintro ⟨f, inj, edges⟩
  apply Nat.not_le.mpr h
  exact imageBound inj (pruneMaps inj edges 2 (pruneMaps inj edges 2
    (pruneMaps inj edges 3 (fun _ _ => mem_univ _))))

set_option maxHeartbeats 2000000 in
theorem counts :
    (core exampleG).card = 2 ∧ (core hOne).card = 4 ∧
    (core hTwo).card = 4 ∧ (core bat).card = 12 := by
  decide +kernel

theorem free : ¬ Contains exampleG hOne ∧ ¬ Contains exampleG hTwo ∧ ¬ Contains exampleG bat := by
  obtain ⟨a,b,c,d⟩ := counts
  exact ⟨obstruction (by rw [a,b]; decide), obstruction (by rw [a,c]; decide),
    obstruction (by rw [a,d]; decide)⟩

def Induced (H : Graph m) (G : Graph n) : Prop :=
  ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ v w, w ∈ G v ↔ f w ∈ H (f v)

theorem reverseSameSize {G H : Graph n} (h : Induced H G) : Contains G H := by
  obtain ⟨f, hf, edges⟩ := h
  let _ : Finite (Fin n) := .intro (Equiv.refl _)
  have inv := Function.rightInverse_surjInv (Finite.surjective_of_injective hf)
  refine ⟨_, inv.injective, ?_⟩
  intro v w hw
  apply (edges _ _).mpr
  rwa [inv, inv]

theorem forkCount : (core fork).card = 8 := by decide +kernel

theorem forkFree : ¬ Induced fork hOne ∧ ¬ Induced fork hTwo ∧ ¬ Induced fork bat := by
  obtain ⟨_,b,c,d⟩ := counts
  refine ⟨fun h => obstruction ?_ (reverseSameSize h),
    fun h => obstruction ?_ (reverseSameSize h), ?_⟩
  · rw [b,forkCount]; decide
  · rw [c,forkCount]; decide
  · rintro ⟨f,h,e⟩
    exact obstruction (H := fork) (G := bat) (by rw [d,forkCount]; decide)
      ⟨f,h,fun v w => (e v w).mp⟩

end Hex
