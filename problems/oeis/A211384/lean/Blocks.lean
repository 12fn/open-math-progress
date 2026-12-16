import Verify

namespace A211384Partial
open OMA.S_oeis_a211384

def rowsGood (f : ℕ → ℕ) (stop : ℕ) : Prop :=
  ∀ i < stop, f i = valueFrom f i

def checkRows (f : ℕ → ℕ) (start len : ℕ) : Bool :=
  (List.range len).all (fun j => f (start+j) == valueFrom f (start+j))

theorem rows_zero (f : ℕ → ℕ) : rowsGood f 0 := by intro i h; omega

theorem rows_extend {f : ℕ → ℕ} {start len : ℕ} (prev : rowsGood f start)
    (h : checkRows f start len = true) : rowsGood f (start + len) := by
  intro i hi
  by_cases hb : i < start
  · exact prev i hb
  · obtain ⟨j, rfl⟩ : ∃ j, i = start + j := ⟨i-start, by omega⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_range.mpr (by omega)))

theorem rows_sound {f : ℕ → ℕ} {stop : ℕ} (h : rowsGood f stop)
    {n : ℕ} (hn : n < stop) : f n = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact (h n hn).trans (valueFrom_correct fun d hd => ih d hd (by omega))

end A211384Partial
