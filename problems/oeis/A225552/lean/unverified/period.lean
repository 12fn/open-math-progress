namespace OMA.A225552Work
open OMA.S_oeis_a225552

def targetValue (n : ℕ) : ℤ :=
  2*n-3+(((n+1)/2 : ℕ) : ℤ)-((n/6 : ℕ) : ℤ)

lemma targetValue_step (n : ℕ) : targetValue (n+6) = targetValue n + 14 := by
  unfold targetValue
  push_cast
  omega

lemma formula_of_six_step
    (hbase : ∀ n : ℕ, 25 ≤ n → n ≤ 30 → (a n : ℤ) = targetValue n)
    (hstep : ∀ n : ℕ, 25 ≤ n → a (n+6) = a n+14) :
    ∀ n : ℕ, 24 < n → (a n : ℤ) = targetValue n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 30
    · exact hbase n (by omega) hsmall
    · have hm : 25 ≤ n-6 := by omega
      have hsum : n-6+6 = n := by omega
      have hi := ih (n-6) (by omega) (by omega)
      calc
        (a n : ℤ) = (a (n-6) : ℤ)+14 := by
          have he := hstep (n-6) hm
          rw [hsum] at he
          exact_mod_cast he
        _ = targetValue (n-6)+14 := by rw [hi]
        _ = targetValue n := by rw [← targetValue_step,hsum]

end OMA.A225552Work
