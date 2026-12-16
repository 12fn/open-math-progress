import J60
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

def events (H j : ℕ) := (2*(j*H)).primesLE \ (2*((j-1)*H)).primesLE

def entries (H r : ℕ) := (blocks H 1 r).biUnion (events H)

theorem event_info : p ∈ events H j ↔
    2*((j-1)*H) < p ∧ p ≤ 2*(j*H) ∧ p.Prime := by
  rw [events,mem_sdiff,mem_primesLE,mem_primesLE]
  grind

theorem event_disjoint (h : j < t) : Disjoint (events H j) (events H t) := by
  apply disjoint_left.mpr
  intro p hp hp'
  have ha := (event_info.mp hp).2.1
  have hb := (event_info.mp hp').1
  have := Nat.mul_le_mul_right H (show j ≤ t-1 by omega)
  omega

theorem entries_card (H r : ℕ) :
    (entries H r).card = ∑ j ∈ blocks H 1 r, (events H j).card := by
  apply card_biUnion
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with h|h
  · exact event_disjoint h
  exact (event_disjoint h).symm

theorem entries_sub (H r : ℕ) : entries H r ⊆ (2*(r*H)).primesLE := by
  intro p hp
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  have h := (mem_prefix.mp hj).2.1
  have he := (event_info.mp hp).2
  exact mem_primesLE.mpr ⟨he.1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right H h)),he.2⟩

theorem events_card (H j : ℕ) :
    (events H (j+1)).card = primeCounting (2*(j*H)+2*H) - primeCounting (2*(j*H)) := by
  rw [events,Nat.add_sub_cancel,Nat.succ_mul j H,mul_add 2]
  have h : (2*(j*H)).primesLE ⊆ (2*(j*H)+2*H).primesLE := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_primesLE.mp hp
    exact mem_primesLE.mpr ⟨by omega,h⟩
  rw [card_sdiff_of_subset h,primesLE_card_eq_primeCounting,primesLE_card_eq_primeCounting]

end
end A239428.Spread
