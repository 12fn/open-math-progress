import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Bitwise

namespace UBP
open Finset

-- A row has bit j set when the vertex may coexist with the (j+1)-st
-- following vertex. m is the mask of available vertices in this suffix.
noncomputable def count : List Nat → Nat → Nat :=
  List.rec (fun _ => 1)
    (fun a _ f m => Nat.rec (motive := fun _ => Nat) 1 (fun t _ =>
       Nat.rec (motive := fun _ => Nat)
         (Nat.add (f (Nat.shiftRight t 1)) (f (Nat.land (Nat.shiftRight t 1) a)))
         (fun _ _ => f (Nat.shiftRight (Nat.succ t) 1)) (Nat.land t 1)) m)

theorem step (a m : Nat) (g : List Nat) :
    count (a :: g) m =
    count g (m >>> 1) + if m.testBit 0 then count g ((m >>> 1) &&& a) else 0 := by
  cases m with
  | zero =>
    have h : count g 0 = 1 := by cases g <;> rfl
    change 1 = count g 0 + 0
    rw [h]
  | succ t =>
    change Nat.rec (motive := fun _ => Nat)
      (count g (t >>> 1) + count g ((t >>> 1) &&& a))
      (fun _ _ => count g (t.succ >>> 1)) (t &&& 1) = _
    rw [Nat.and_one_is_mod, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one t with h|h
    · rw [h, show t.succ % 2 = 1 by omega,
          show t.succ >>> 1 = t >>> 1 by simp [Nat.shiftRight_succ]; omega]
      rfl
    · rw [h, show t.succ % 2 = 0 by omega]
      rfl

def Compatible (g : List Nat) (s : Finset Nat) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → (g[i]?.getD 0).testBit (j - (i+1)) = true

noncomputable def family (g : List Nat) (m : Nat) : Finset (Finset Nat) := by
  classical
  exact (range g.length).powerset.filter (fun s =>
    (∀ i ∈ s, m.testBit i = true) ∧ Compatible g s)

theorem member (g : List Nat) (m : Nat) (s : Finset Nat) :
    s ∈ family g m ↔ (∀ i ∈ s, i < g.length) ∧
    (∀ i ∈ s, m.testBit i = true) ∧ Compatible g s := by
  classical
  simp [family, subset_iff]

def skip (s : Finset Nat) := s.image Nat.succ
def takeHead (s : Finset Nat) := insert 0 (skip s)

@[simp] theorem not_skip (s : Finset Nat) : 0 ∉ skip s := by simp [skip]
@[simp] theorem mem_skip (s : Finset Nat) (i : Nat) : i+1 ∈ skip s ↔ i ∈ s := by
  simp [skip]
@[simp] theorem mem_take (s : Finset Nat) (i : Nat) : i+1 ∈ takeHead s ↔ i ∈ s := by
  simp [takeHead]

theorem skip_iff (g : List Nat) (a m : Nat) (s : Finset Nat) :
    skip s ∈ family (a::g) m ↔ s ∈ family g (m >>> 1) := by
  simp [member, Compatible, skip, Nat.testBit_shiftRight, Nat.add_comm 1]

theorem take_iff (g : List Nat) (a m : Nat) (s : Finset Nat) :
    takeHead s ∈ family (a::g) m ↔
    m.testBit 0 = true ∧ s ∈ family g ((m >>> 1) &&& a) := by
  simp [member, Compatible, takeHead, skip, Nat.testBit_shiftRight, Nat.add_comm 1,
    Nat.testBit_and, forall_and]
  tauto

theorem split (g : List Nat) (a m : Nat) :
    family (a::g) m =
    (family g (m >>> 1)).image skip ∪
    (if m.testBit 0 then (family g ((m >>> 1) &&& a)).image takeHead else ∅) := by
  ext s
  rw [mem_union, mem_image]
  have aux : ∀ (b : Bool) (t : Finset (Finset Nat)),
      s ∈ (if b then t.image takeHead else ∅) ↔ b = true ∧ ∃ u ∈ t, takeHead u = s :=
    by intro b t; cases b <;> simp
  rw [aux]
  constructor
  · intro h
    let u := (range g.length).filter fun i => i+1 ∈ s
    have hu (i : Nat) : i ∈ u ↔ i+1 ∈ s := by
      simp only [u, mem_filter, mem_range]
      exact and_iff_right_of_imp fun hi => Nat.lt_of_succ_lt_succ ((member _ _ _ |>.mp h).1 _ hi)
    by_cases hs : 0 ∈ s
    · have e : takeHead u = s := by
        ext i
        cases i with
        | zero => simp [takeHead, hs]
        | succ i => exact (mem_take u i).trans (hu i)
      rw [← e, take_iff] at h
      exact .inr ⟨h.1, u, h.2, e⟩
    · have e : skip u = s := by
        ext i
        cases i with
        | zero => simp [hs]
        | succ i => exact (mem_skip u i).trans (hu i)
      rw [← e, skip_iff] at h
      exact .inl ⟨u,h,e⟩
  · rintro (⟨t,ht,rfl⟩|⟨b,t,ht,rfl⟩)
    · exact (skip_iff ..).mpr ht
    · exact (take_iff ..).mpr ⟨b,ht⟩

theorem correct (g : List Nat) (m : Nat) : (family g m).card = count g m := by
  induction g generalizing m with
  | nil =>
    have h : family [] m = {∅} := by
      ext s
      simp [family, Compatible]
      rintro rfl; simp
    rw [h, card_singleton]
    rfl
  | cons a g ih =>
    have hs : Function.Injective skip := by
      intro s t h
      ext i
      rw [← mem_skip s i, ← mem_skip t i, h]
    have ht : Function.Injective takeHead := by
      intro s t h
      ext i
      rw [← mem_take s i, ← mem_take t i, h]
    have hd (u v : Finset (Finset Nat)) : Disjoint (u.image skip) (v.image takeHead) := by
      rw [disjoint_left]
      intro s h k
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      obtain ⟨y,_,e⟩ := mem_image.mp k
      exact not_skip x (e ▸ (show 0 ∈ takeHead y by simp [takeHead]))
    rw [split, step]
    split
    · rw [card_union_of_disjoint (hd ..), card_image_of_injective _ hs,
           card_image_of_injective _ ht, ih, ih]
    · rw [union_empty, card_image_of_injective _ hs, ih, Nat.add_zero]

noncomputable def antichains (g : List Nat) : Finset (Finset Nat) := by
  classical
  exact (range g.length).powerset.filter (Compatible g)

theorem enumerate (g : List Nat) :
    (antichains g).card = count g (2^g.length - 1) := by
  classical
  rw [← correct]
  congr 1
  ext s
  simp [antichains, member, subset_iff, Nat.testBit_two_pow_sub_one]

end UBP
