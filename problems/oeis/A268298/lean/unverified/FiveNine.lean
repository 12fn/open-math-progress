import Wide
open Finset OMA.S_oeis_a268298
namespace A268298

def shortC (n k : ℕ) := if n<k then 0 else fastC n k

lemma choose_short (n k : ℕ) : n.choose k = shortC n k := by
  rw [shortC]
  split
  · exact Nat.choose_eq_zero_of_lt (by assumption)
  · exact Nat.choose_eq_descFactorial_div_factorial _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma five_nine_seed : ¬ (5:ℤ)^9 ∣ inner 5 7 9 1 := by
  simp only [inner, sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma five_nine_low : inner 5 1 9 1 ≠ F (5^3) 9 ∧ inner 5 3 9 1 ≠ F (5^5) 9 ∧
    inner 5 5 9 1 ≠ F (5^7) 9 := by
  simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel

theorem five_nine {s : ℕ} (hs : 0 < s) : a (3^1*5^(2*s+1)) ≠ 1 := by
  intro he
  have hp : Nat.Prime 5 := by decide
  rw [show 2*s+1=2*s-1+2 by omega] at he
  have hh := (inner_endpoint hp (by decide) (by decide) he).2
  by_cases h : s < 4
  · interval_cases s
    · exact five_nine_low.1 hh
    · exact five_nine_low.2.1 hh
    · exact five_nine_low.2.2 hh
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [show 2*s-1=7+2*i by omega] at hh
  apply inner_persist hp (by decide : 0 < 9) (by decide : 0 < 1) (by decide) five_nine_seed i
  change inner 5 (7+2*i) 9 1 = F (5^(7+2*i+2)) 9 at hh
  rw [hh]
  exact (pow_dvd_pow _ (by omega : 9+i ≤ 7+2*i+2)).trans
    (Int.modEq_zero_iff_dvd.mp (F_mod hp (dvd_refl (5^(7+2*i+2))) (by positivity)
      (by decide : 1 < 9) (by decide)))
#print axioms five_nine
