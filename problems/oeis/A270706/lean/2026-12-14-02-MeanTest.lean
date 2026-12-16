import Short
namespace A270706
open Finset

def mulAvg (n T : ℕ) : ℤ :=
  ∑ q ∈ Icc 1 T, chi q * (rootsAt n q).card * (T.factorial/q:ℕ)

lemma clearAvg (n T : ℕ) : (mulAvg n T:ℝ) = T.factorial * shortAvg n T := by
  rw [mulAvg,Int.cast_sum,shortAvg,mul_sum]
  apply sum_congr rfl
  intro q hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp hq
  have he : ((T.factorial/q:ℕ):ℝ) * q = T.factorial := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_factorial h1 h2)
  have hp : 0 < q := h1
  simp only [Int.cast_mul,Int.cast_natCast]
  rw [←he]
  field_simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem neg_shortAvg : shortAvg 10032693 31 < 0 := by
  have h : mulAvg 10032693 31 < 0 := by decide +kernel
  have h' : (mulAvg 10032693 31:ℝ) < 0 := by exact_mod_cast h
  rw [clearAvg] at h'
  exact neg_of_mul_neg_right h' (by positivity)
end A270706
