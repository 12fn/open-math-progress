namespace A126326GeneratingFunction
open OMA.S_oeis_a126326 A126326Squares

theorem tail_identification
    (hr : ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6))
    (n : ℕ) : (a (n+12) : ℤ) = tail n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<6
    · interval_cases n
      all_goals try norm_num [tail,Function.iterate_succ_apply,baseStep,
        A126326Certificate.value12,A126326Certificate.value13,A126326Certificate.value14,
        A126326Certificate.value15,A126326Certificate.value16]
      have h17 := hr 17 (by decide)
      norm_num [A126326Certificate.value15,A126326Certificate.value13,
        A126326Certificate.value11] at h17
      exact h17
    · have hn6 : 6≤n := by omega
      have h := hr (n+12) (by omega)
      rw [show n+12-2=(n-2)+12 by omega,show n+12-4=(n-4)+12 by omega,
        show n+12-6=(n-6)+12 by omega,
        ih (n-2) (by omega),ih (n-4) (by omega),ih (n-6) (by omega)] at h
      rw [h]
      have ht := tail_recurrence (n-6)
      rw [show n-6+6=n by omega,show n-6+4=n-2 by omega,show n-6+2=n-4 by omega] at ht
      exact ht.symm

end A126326GeneratingFunction
