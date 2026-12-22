import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

open Finset
namespace Binding

/-- A nonnegative gap with zero endpoints cannot be convex wherever positive. -/
theorem gap_zero (n : ℕ) (g : ℕ → ℝ)
    (start : g 0 = 0) (finish : g n = 0)
    (nonneg : ∀ i, i ≤ n → 0 ≤ g i)
    (h : ∀ i, 0 < i → i < n → 0 < g i → 2*g i ≤ g (i-1) + g (i+1)) :
    ∀ i, i ≤ n → g i = 0 := by
  have up : ∀ i, i < n → g i ≤ g (i+1) := by
    intro i hi
    induction i with
    | zero => rw [start]; exact nonneg 1 hi
    | succ i ih =>
      have a := ih (by omega)
      by_cases pos : 0 < g (i+1)
      · have b := h (i+1) (by omega) hi pos
        rw [Nat.add_sub_cancel] at b
        linarith
      · exact le_trans (le_of_not_gt pos) (nonneg _ hi)
  intro i hi
  have bound : ∀ d, i+d ≤ n → g i ≤ g (i+d) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      exact le_trans (ih (by omega)) (up (i+d) (by omega))
  have b := bound (n-i) (by omega)
  rw [Nat.add_sub_of_le hi, finish] at b
  exact le_antisymm b (nonneg i hi)

/-- A proof for arbitrary three lists of real entries. F and M are the
column and global optima, specified by bounds and attainment. -/
theorem three_lists {n : ℕ} (w : Fin 3 → Fin n → ℝ)
    (F : Fin 3 → ℕ → ℝ) (M : ℕ → ℝ)
    (upper : ∀ j (s : Finset (Fin n)), ∑ a ∈ s, w j a ≤ F j s.card)
    (attain : ∀ j k, k ≤ n → ∃ s : Finset (Fin n),
      s.card = k ∧ ∑ a ∈ s, w j a = F j k)
    (dom : ∀ j k, k ≤ n → F j k ≤ M k)
    (ends : ∀ j, M 0 = F j 0 ∧ M n = F j n)
    (winners : ∀ k, 0 < k → k < n →
      ∃ p : Fin 3 → Fin 3 × Finset (Fin n), Function.Injective p ∧
        ∀ i, (p i).2.card = k ∧ ∑ a ∈ (p i).2, w (p i).1 a = M k) :
    ∀ j k, k ≤ n → M k = F j k := by
  intro j k hk
  suffices M k - F j k = 0 from sub_eq_zero.mp this
  apply gap_zero n (fun d => M d - F j d) (sub_eq_zero.mpr (ends j).1)
    (sub_eq_zero.mpr (ends j).2) (fun d hd => sub_nonneg.mpr (dom j d hd)) _ k hk
  intro d hd dn positive
  change 0 < M d - F j d at positive
  have concave : F j (d-1) + F j (d+1) ≤ 2*F j d := by
    obtain ⟨s, hs, us⟩ := attain j (d-1) (by omega)
    obtain ⟨t, ht, ut⟩ := attain j (d+1) dn
    obtain ⟨a, ha, na⟩ := exists_mem_notMem_of_card_lt_card (s := s) (t := t) (by omega)
    have b := upper j (insert a s)
    have c := upper j (t.erase a)
    rw [card_insert_of_notMem na, hs, Nat.sub_add_cancel hd, sum_insert na] at b
    rw [card_erase_of_mem ha, ht, Nat.add_sub_cancel] at c
    linarith [sum_erase_add t (w j) ha]
  obtain ⟨p, inj, win⟩ := winners d hd dn
  have same : ¬ Function.Injective (fun i => (p i).1) := by
    intro h
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective h j
    have v := upper (p i).1 (p i).2
    rw [(win i).1, (win i).2, show (p i).1 = j from hi] at v
    linarith
  obtain ⟨i,l,eq,ne⟩ : ∃ i l, (p i).1 = (p l).1 ∧ i ≠ l := by
    by_contra h
    apply same
    intro i l eq
    by_contra ne
    exact h ⟨i,l,eq,ne⟩
  have ns : ¬ (p i).2 ⊆ (p l).2 := by
    intro sub
    apply ne
    apply inj
    exact Prod.ext eq (eq_of_subset_of_card_le sub (by rw [(win i).1, (win l).1]))
  obtain ⟨a, ha, na⟩ := not_subset.mp ns
  have b := upper (p i).1 ((p i).2.erase a)
  have c := upper (p l).1 (insert a (p l).2)
  rw [card_erase_of_mem ha, (win i).1, eq] at b
  rw [card_insert_of_notMem na, (win l).1, sum_insert na, (win l).2] at c
  have u := sum_erase_add (p i).2 (w (p i).1) ha
  rw [(win i).2, eq] at u
  linarith [dom (p l).1 (d-1) (by omega), dom (p l).1 (d+1) dn]

#print axioms three_lists
end Binding
