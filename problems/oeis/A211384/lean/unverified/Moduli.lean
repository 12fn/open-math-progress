import Cubic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity

namespace A211384Partial
open OMA.S_oeis_a211384
set_option maxHeartbeats 1000000

theorem modulus_lower {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    (n : ℝ)^(3/2 : ℝ) ≤ (1082 : ℝ)^3 * ((n.properDivisors.lcm a : ℕ) : ℝ) := by
  obtain ⟨d,hd,hsq⟩ := large_cofactor hn hc
  have hL : 0 < n.properDivisors.lcm a := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun _ hm => (term_pos (Nat.pos_of_mem_properDivisors hm)).ne')
  have ha : a d ≤ n.properDivisors.lcm a := Nat.le_of_dvd hL (Finset.dvd_lcm hd)
  have hcast : (n : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast hsq
  calc
    (n : ℝ)^(3/2 : ℝ) ≤ ((d : ℝ)^2)^(3/2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by norm_num)
    _ = (d : ℝ)^3 := by
      rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    _ ≤ _ := by exact_mod_cast (cubic_lower d).trans (Nat.mul_le_mul_left (1082^3) ha)

theorem summable_composite_reciprocal :
    Summable (fun n : ℕ =>
      if 1 < n ∧ ¬ n.Prime then 1/((n.properDivisors.lcm a : ℕ) : ℝ) else 0) := by
  have hs := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).mul_left
    ((1082 : ℝ)^3)
  apply Summable.of_nonneg_of_le _ _ hs
  · intro n
    split <;> positivity
  · intro n
    split
    · rename_i h
      have hl : 0 < ((n.properDivisors.lcm a : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero
          (Finset.lcm_ne_zero_iff.mpr fun _ hm => (term_pos (Nat.pos_of_mem_properDivisors hm)).ne')
      have hn : 0 < (n : ℝ)^(3/2 : ℝ) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (Nat.zero_lt_of_lt h.1)) _
      rw [mul_one_div, div_le_div_iff₀ hl hn, one_mul]
      exact modulus_lower h.1 h.2
    · positivity

end A211384Partial
