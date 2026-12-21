import Count

noncomputable section
namespace Cel

-- m is n - 1, so Fin (m+1) has a last index even at m = 0.
def heights (m : ℕ) : Heights (Fin (m+1)) where
  h i := i.val + (1:ℝ)
  c i := 4 * (m+1:ℝ) * (i.val+1:ℝ)
  L := (m+1:ℝ)
  C := 4 * (m+1:ℝ) * (m+1:ℝ)
  T := 10 * (4 * (m+1:ℝ) * (m+1:ℝ) + (m+1:ℝ))
  pos i := by positivity
  mono := by
    intro i j l
    exact add_lt_add_left (Nat.cast_lt.mpr l : (i.val:ℝ) < j.val) _
  low i := by
    have h : i.val ≤ m := Nat.le_of_lt_succ i.isLt
    gcongr
  sep := by
    intro i j p
    have e : i.val + 1 ≤ j.val := p
    have b : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast e
    nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ (m:ℝ) by positivity)]
  mid i := by nlinarith
  high i := by
    have h : i.val ≤ m := Nat.le_of_lt_succ i.isLt
    gcongr
  big := by nlinarith

-- Entries count the decorated lower mixed cells. Restore the factor for
-- the real supports by scaling every distance triangle back by 2.
def mixedCellSum (m : ℕ) := 2^(m+1) * Nat.card {s // Good (heights m) s}

theorem formula (m : ℕ) :
    mixedCellSum m = (9 * (m+1)^2 + (m+1) + 2) * 2^m := by
  have a := count (heights m)
  rw [Nat.card_fin] at a
  rw [mixedCellSum,pow_succ,mul_assoc,a,mul_comm]

theorem finite_cells (m : ℕ) : Finite {s // Good (heights m) s} := by
  have p := count (heights m)
  exact Nat.finite_of_card_ne_zero (by intro e; rw [e] at p; omega)

#print axioms formula
#print axioms finite_cells
end Cel
