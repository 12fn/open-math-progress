import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Finset
namespace Counting

-- h+1 PBD. Only the two allowed residue classes of the block sizes
-- and the global number of ordered pairs are needed here.
theorem parity (sizes : List ℕ) (h : ℕ) (hh : h % 4 = 1)
    (ok : ∀ s ∈ sizes, s % 4 = 0 ∨ s % 4 = 3)
    (total : (sizes.map (fun s => s*(s-1))).sum = h*(h+1)) :
    sizes.sum % 2 = 1 := by
  have key (b : List ℕ) (good : ∀ s ∈ b, s % 4 = 0 ∨ s % 4 = 3) :
      (b.map (fun s => s*(s-1))).sum % 4 = 2 * (b.sum % 2) := by
    induction b with
    | nil => rfl
    | cons s b ih =>
      have ih' := ih (fun i hi => good i (List.mem_cons_of_mem _ hi))
      have hs := good s (List.mem_cons_self ..)
      have t : s*(s-1) % 4 = 2 * (s % 2) := by
        rw [Nat.mul_mod]
        rcases hs with hz|hz <;> rw [hz] <;> omega
      simp only [List.map_cons,List.sum_cons]
      omega
  have hu := key sizes ok
  rw [total,Nat.mul_mod,hh] at hu
  omega

-- I indexes the circles, X the outer states and F the fibres.
-- A circle may use any state selecting its fibre.
theorem assign {I X F : Type*} [Fintype I] [Fintype X] [DecidableEq F] [DecidableEq X]
    (home : I → F) (selects : X → Finset F) (D m g : ℕ)
    (size : ∀ x, #(selects x) ≤ g)
    (load : ∀ f, #{i | home i = f} ≤ m)
    (regular : ∀ f, #{x | f ∈ selects x} = D)
    (large : g*m < D) :
    ∃ f : I → X, Function.Injective f ∧ ∀ i, home i ∈ selects (f i) := by
  classical
  let t (i : I) := univ.filter (fun x => home i ∈ selects x)
  have degree (x : X) (s : Finset I) : #{i | i ∈ s ∧ x ∈ t i} ≤ D := by
    calc
      _ ≤ #((selects x).biUnion (fun f => univ.filter (fun i => home i = f))) := by
        apply Finset.card_le_card
        intro i hi
        exact mem_biUnion.mpr ⟨home i,(mem_filter.mp (mem_filter.mp hi).2.2).2,
          mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      _ ≤ ∑ f ∈ selects x, #{i | home i = f} := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ selects x, m := sum_le_sum (fun f _ => load f)
      _ = #(selects x) * m := by simp
      _ ≤ D := (Nat.mul_le_mul_right _ (size x)).trans large.le
  have hall : ∀ s : Finset I, #s ≤ #(s.biUnion t) := by
    intro s
    apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt large)
    calc
      _ = ∑ i ∈ s, #(t i) := by simp [t,regular]
      _ = ∑ x ∈ s.biUnion t, #{i | i ∈ s ∧ x ∈ t i} := sum_card_eq_sum_biUnion_card t s
      _ ≤ ∑ _x ∈ s.biUnion t, D := sum_le_sum (fun x _ => degree x s)
      _ = _ := by simp
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f,hf,fun i => (mem_filter.mp (hs i)).2⟩

#print axioms parity
#print axioms assign
end Counting
