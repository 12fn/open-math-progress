import D9
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem previous_gap (x : ℕ) : ∃ i : ℕ, ¬(intervalCount (x-i)).Prime :=
  ⟨x,fun h => (by have := pos_of_good h;omega)⟩

noncomputable def back (x : ℕ) := Nat.find (previous_gap x)

theorem depth {x a : ℕ} : deep a x ↔ a < back x := by
  constructor
  · intro h
    by_contra! hl
    exact Nat.find_spec (previous_gap x) (h _ hl)
  intro h i hi
  exact not_not.mp (Nat.find_min (previous_gap x) (hi.trans_lt h))

theorem back_pos {x : ℕ} (h : (intervalCount x).Prime) : 0 < back x := by
  apply depth.mp
  intro i hi
  simpa [show i=0 by omega]

theorem back_le (x : ℕ) : back x ≤ x := by
  by_contra! h
  exact lt_irrefl _ (deep_gt (depth.mpr h))

def tent (l r t : ℕ) := min l (t+1) - (t+1-r)

theorem choices_end {m t x : ℕ} (hx : endsAt x) :
    (choices m t x).card = tent (back x) (back (m-x)) t := by
  have he : choices m t x = Ico (t+1-back (m-x)) (min (back x) (t+1)) := by
    ext a
    simp only [mem_choices,depth,mem_Ico,hx,or_true,and_true]
    omega
  rw [he,Nat.card_Ico,tent]

theorem choices_inner {m t x : ℕ} (hx : ¬endsAt x) (hy : (intervalCount (m-x)).Prime) :
    (choices m t x).card = if t < back x then 1 else 0 := by
  have he : choices m t x = if t < back x then {t} else ∅ := by
    ext a
    rw [mem_choices,depth,depth]
    have := back_pos hy
    simp only [hx,or_false]
    split
    · rw [mem_singleton];omega
    · exact iff_of_false (fun h => by omega) (notMem_empty _)
  rw [he]
  split <;> simp

end A239428.Runs
