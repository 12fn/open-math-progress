import Omit
namespace TernaryBound
open Finset

lemma value_eq {d x : ℕ} (hd : d ≤ 881) (hx : x ≤ 881) :
    Short.value d x = Short.trinum d x := by
  rw [Short.value, Nat.shiftRight_eq_div_pow, pow_mul, ← Short.table_lane hd x hx]
  rfl

lemma scalar_at {w : ℕ} (hw : 370 ≤ w) (hu : w < 470) : scalar w = true := by
  have h := List.all_eq_true.mp scalar_verified (w-370) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hw] using h
