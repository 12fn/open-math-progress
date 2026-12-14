import Mathlib

namespace ReverseAddCarry

def nextCarry (s c : ℕ) : ℕ := (s + c) / 10
def outputDigit (s c : ℕ) : ℕ := (s + c) % 10

lemma carry_le_one {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) : nextCarry s c ≤ 1 := by
  unfold nextCarry
  omega

lemma digit_lt_ten (s c : ℕ) : outputDigit s c < 10 := by
  unfold outputDigit
  omega

lemma column_equation (s c : ℕ) :
    outputDigit s c + 10 * nextCarry s c = s + c := by
  exact Nat.mod_add_div (s+c) 10

lemma carry_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
    nextCarry s c = if s < 9 then 0 else if s = 9 then c else 1 := by
  unfold nextCarry
  split_ifs <;> omega

lemma mirrored_columns {s c d : ℕ} (_hs : s ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) :
    outputDigit s c = outputDigit s d ∨
    outputDigit s c + 1 = outputDigit s d ∨
    outputDigit s d + 1 = outputDigit s c ∨
    (outputDigit s c = 0 ∧ outputDigit s d = 9) ∨
    (outputDigit s c = 9 ∧ outputDigit s d = 0) := by
  unfold outputDigit
  omega

lemma equal_carry_of_non_nine {s c d : ℕ} (hs : s ≤ 18)
    (hc : c ≤ 1) (hd : d ≤ 1) (hn : s ≠ 9) : nextCarry s c = nextCarry s d := by
  rw [carry_cases hs hc, carry_cases hs hd]
  split_ifs <;> rfl

lemma zero_digit_cases {s c : ℕ} (hs : s ≤ 18) (hc : c ≤ 1) :
    outputDigit s c = 0 ↔ (s = 0 ∧ c = 0) ∨ (s = 9 ∧ c = 1) ∨ (s = 10 ∧ c = 0) := by
  unfold outputDigit
  omega

end ReverseAddCarry
