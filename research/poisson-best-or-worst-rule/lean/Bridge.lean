import OptBW
import Mathlib.Data.Rat.Floor
namespace BW
/-- RESULT.md's three-case formula, literally. -/
theorem three_case (m : ℕ) : cutoff m =
    if m ≤ 4 then 0 else if m ≤ 15 then (m-1)/2 else m/2-1 := by
  unfold cutoff idx winner; split_ifs <;> omega
lemma fl (m : ℕ) : ⌊(m:ℚ)/2 - 1⌋ = (m:ℤ)/2 - 1 := by
  rw [Int.floor_sub_one]
  congr 1
  exact_mod_cast Rat.floor_natCast_div_natCast m 2
/-- The printed floor of a rational, and the exact exception list for m > 1. -/
theorem exceptions {m : ℕ} (hm : 1 < m) :
    ((cutoff m : ℤ) ≠ ⌊(m:ℚ)/2 - 1⌋) ↔ m=4 ∨ m=5 ∨ m=7 ∨ m=9 ∨ m=11 ∨ m=13 ∨ m=15 := by
  rw [fl, integer_rule]; split_ifs <;> omega
/-- F at zero is the printed p. 102 formula (k=2 term split off). -/
theorem F_zero_printed {x : ℝ} (hx : 0 < x) :
    F x 0 = x/Real.exp x + x^2/(2*Real.exp x) +
      ∑' n : ℕ, 2/((n+3:ℕ):ℝ) * (x^(n+3)/(Real.exp x * (n+3).factorial)) := by
  have h : ∑' n : ℕ, 2/((n+3:ℕ):ℝ) * (x^(n+3)/(Real.exp x * (n+3).factorial))
      = 2*Real.exp (-x) * series x 1 3 := by
    unfold series
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold b
    rw [Real.exp_neg]
    have h1 : ((n+3:ℕ):ℝ) ≠ 0 := by positivity
    have h2 : ((n+3:ℕ):ℝ) - 1 ≠ 0 := by push_cast; have : (0:ℝ) ≤ n := by positivity
                                        linarith
    have h3 : ((n+3).factorial:ℝ) ≠ 0 := by positivity
    field_simp
  rw [h]
  simp only [F, if_true]
  rw [series_step hx (le_refl 2)]
  unfold b
  rw [Real.exp_neg]
  norm_num [Nat.factorial]
  field_simp
  ring
#print axioms three_case
#print axioms exceptions
#print axioms F_zero_printed
end BW
