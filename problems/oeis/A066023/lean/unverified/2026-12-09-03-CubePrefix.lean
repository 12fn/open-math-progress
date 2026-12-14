import Mathlib
namespace A066023Investigation

def cubicPrefix (b : ℤ) : ℤ := (b^7+1)*(b^2-b+1)

lemma cubic_prefix_dvd (b : ℤ) : cubicPrefix b ∣ (b^3)^7+1 := by
  refine ⟨b^12+b^11-b^9-b^8+b^6-b^4-b^3+b+1,?_⟩
  dsimp [cubicPrefix]
  ring

lemma cubic_prefix_bounds {b : ℤ} (hb : 2 ≤ b) :
    cubicPrefix b < b^9 ∧ b^9 < 2*cubicPrefix b := by
  have hb0 : 0 ≤ b := by omega
  have hb1 : 1 ≤ b := by omega
  have h27 : b^2 ≤ b^7 := pow_le_pow_right₀ hb1 (by decide)
  have hsmall : 2 ≤ b^7-b := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ b-1 by omega)
  have h1 : 0 ≤ b^7*((b-1)^2+1) := by positivity
  have h2 : 0 ≤ b*(b-1) := by positivity
  dsimp [cubicPrefix]
  constructor <;> nlinarith

lemma two_representatives {Q B m : ℕ} (hQ : 0 < Q) (hB : B ≤ 2*Q) (hm : m < B) :
    m=m%Q ∨ m=Q+m%Q := by
  have hq : m/Q < 2 := (Nat.div_lt_iff_lt_mul hQ).mpr (by omega)
  have he := Nat.mod_add_div m Q
  have hcases : m/Q=0 ∨ m/Q=1 := by
    by_cases h : m/Q=0
    · exact Or.inl h
    · exact Or.inr (le_antisymm (Nat.le_of_lt_succ hq) (Nat.one_le_iff_ne_zero.mpr h))
  rcases hcases with h | h
  · left; simpa [h] using he.symm
  · right; simpa [h,add_comm] using he.symm

end A066023Investigation
#print axioms A066023Investigation.cubic_prefix_dvd
#print axioms A066023Investigation.cubic_prefix_bounds
#print axioms A066023Investigation.two_representatives
