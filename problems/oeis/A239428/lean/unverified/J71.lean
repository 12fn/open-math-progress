import J70
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def missed (N L : ℕ) := ((intervalCount (2*N)).primesLE \ (intervalCount N).primesLE) \
    (short N L).image intervalCount

def cells (N H L : ℕ) := (Icc 1 (2*N)).filter fun j =>
    j*H ≤ 2*N ∧ ∃ x ∈ long N L, (j-1)*H < x ∧ x ≤ j*H

theorem cells_info (hj : j ∈ cells N H L) : 0 < j ∧ j*H ≤ 2*N :=
  ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2.1⟩

theorem missed_info (hp : p ∈ missed N L) :
    p.Prime ∧ intervalCount N < p ∧ p ≤ intervalCount (2*N) ∧
      ∀ x ∈ short N L, intervalCount x ≠ p := by
  obtain ⟨hp,hm⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hp,hl⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨he,hp⟩ := Nat.mem_primesLE.mp hp
  exact ⟨hp,lt_of_not_ge (fun h => hl (Nat.mem_primesLE.mpr ⟨h,hp⟩)),he,fun x hx hu => hm (mem_image.mpr ⟨x,hx,hu⟩)⟩

theorem missed_card (N L : ℕ) :
    height (2*N) ≤ height N + (short N L).card + (missed N L).card := by
  have hs : (intervalCount (2*N)).primesLE ⊆
      ((intervalCount N).primesLE ∪ (short N L).image intervalCount) ∪ missed N L := by
    intro p hp
    by_cases h : p ∈ (intervalCount N).primesLE
    · exact mem_union_left _ (mem_union_left _ h)
    by_cases ht : p ∈ (short N L).image intervalCount
    · exact mem_union_left _ (mem_union_right _ ht)
    exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hp,h⟩,ht⟩)
  rw [height,height,← primesLE_card_eq_primeCounting,← primesLE_card_eq_primeCounting]
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _))

theorem missed_sub : missed N L ⊆ (ceiling (2*N) k).primesLE := by
  intro p hp
  obtain ⟨hp,_,hu,_⟩ := missed_info hp
  exact mem_primesLE.mpr ⟨hu.trans ((Nat.sub_le _ _).trans (Nat.le_add_right ..)),hp⟩

theorem cross_blocks (h : r ≤ t) (hb : intervalCount (r*H) < p)
    (ht : p ≤ intervalCount (t*H)) :
    ∃ j, r ≤ j ∧ j < t ∧ intervalCount (j*H) < p ∧ p ≤ intervalCount ((j+1)*H) := by
  induction t, h using Nat.le_induction with
  | base => omega
  | succ t h ih =>
    rcases lt_or_ge (intervalCount (t*H)) p with he|he
    · exact ⟨t,h,by omega,he,ht⟩
    obtain ⟨j,h₁,h₂,h₃⟩ := ih he
    exact ⟨j,h₁,by omega,h₃⟩

end
end A239428.Partial
