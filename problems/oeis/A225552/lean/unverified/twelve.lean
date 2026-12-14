namespace OMA.A225552Work
open OMA.S_oeis_a225552

lemma targetValue_twelve_step (n : ℕ) : targetValue (n+12) = targetValue n + 28 := by
  unfold targetValue
  push_cast
  omega

lemma formula_of_twelve_step
    (hbase : ∀ n : ℕ, 25 ≤ n → n ≤ 36 → (a n : ℤ) = targetValue n)
    (hstep : ∀ n : ℕ, 25 ≤ n → a (n+12) = a n+28) :
    ∀ n : ℕ, 24 < n → (a n : ℤ) = targetValue n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 36
    · exact hbase n (by omega) hsmall
    · have hm : 25 ≤ n-12 := by omega
      have hsum : n-12+12 = n := by omega
      have hi := ih (n-12) (by omega) (by omega)
      calc
        (a n : ℤ) = (a (n-12) : ℤ)+28 := by
          have he := hstep (n-12) hm
          rw [hsum] at he
          exact_mod_cast he
        _ = targetValue (n-12)+28 := by rw [hi]
        _ = targetValue n := by rw [← targetValue_twelve_step,hsum]

lemma a_le_of_depth_compression {n m c : ℕ} (hn : 3 ≤ n)
    (hc : ∀ wk q bk k, Start n wk q bk → IsLeast {j | Win n j wk q bk} k →
      ∃ w r b j, Start m w r b ∧ IsLeast {i | Win m i w r b} j ∧ k ≤ j+c) :
    a n ≤ a m+c := by
  obtain ⟨wk,q,bk,hs,hk⟩ := a_attained_of_three_le hn
  obtain ⟨w,r,b,j,hs',hj,hbound⟩ := hc wk q bk (a n) hs hk
  have hle := least_length_le_a hs' hj
  omega

end OMA.A225552Work
