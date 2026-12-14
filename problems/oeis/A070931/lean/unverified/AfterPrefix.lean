import FilterPrefix

namespace OMA.A070931Work
open OMA.S_oeis_a070931 PowerSeries
lemma nth_le_enumerator (n : ℕ) : Nat.nth P n ≤ enumerator n := by
  apply Nat.nth_le_of_strictMonoOn_of_mapsTo enumerator
  · intro m _
    exact enumerator_mem m
  · exact enumerator_strictMono.strictMonoOn _

lemma first_eleven_of_prefix
    (h : ∀ k < 531442, P k ↔ InitialKnown k) :
    ∀ n ≤ 10, a (n+1) = enumerator n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    change Nat.nth P n = enumerator n
    have hu := nth_le_enumerator n
    have hm := Nat.nth_mem_of_infinite P_infinite n
    have hub : Nat.nth P n < 531442 := by
      have he : enumerator n ≤ 531441 := calc
        enumerator n ≤ enumerator 10 := enumerator_strictMono.monotone hn
        _ = 531441 := by norm_num [enumerator]
      omega
    have hk := (h _ hub).mp hm
    unfold InitialKnown at hk
    cases n with
    | zero =>
      norm_num [enumerator] at hu ⊢
      have hp := hm.1
      omega
    | succ m =>
      have hp : Nat.nth P m = enumerator m := by
        simpa only [a, Nat.add_sub_cancel] using ih m (by omega) (by omega)
      have hs := Nat.nth_strictMono P_infinite (Nat.lt_succ_self m)
      rw [hp] at hs
      have hm9 : m ≤ 9 := by omega
      interval_cases m <;> norm_num [enumerator] at hu hs hk ⊢ <;> omega

lemma recurrence_implies_expected
    (hinit : ∀ n ≤ 10, a (n+1)=enumerator n)
    (hr : ∀ n > 11, (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+
      21*a (n-5)-7*a (n-6)+a (n-7)) : ∀ n > 0, a n=expected n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 11
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [show m.succ=m+1 from rfl, expected_succ_eq_enumerator]
      exact hinit m (by omega)
    · have hrec := hr n (by omega)
      have hexp := expected_recurrence n (by omega)
      rw [ih (n-1) (by omega) (by omega), ih (n-2) (by omega) (by omega),
        ih (n-3) (by omega) (by omega), ih (n-4) (by omega) (by omega),
        ih (n-5) (by omega) (by omega), ih (n-6) (by omega) (by omega),
        ih (n-7) (by omega) (by omega)] at hrec
      exact_mod_cast hrec.trans hexp.symm

lemma recurrence_implies_claim
    (hinit : ∀ n ≤ 10, a (n+1)=enumerator n)
    (hr : ∀ n > 11, (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+
      21*a (n-5)-7*a (n-6)+a (n-7)) : Claim := by
  refine ⟨?_, hr⟩
  have hs : (mk fun n => if n=0 then (0 : ℚ) else (a n : ℚ)) =
      (mk fun n => (expected n : ℚ)) := by
    ext n
    by_cases hn : n=0
    · subst n; simp [expected]
    · simp only [coeff_mk, if_neg hn, recurrence_implies_expected hinit hr n (by omega)]
  rw [hs]
  exact expected_generating_function

lemma recurrence_iff_classification :
    (∀ n > 11, (a n : ℤ) = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+
      21*a (n-5)-7*a (n-6)+a (n-7)) ↔
      (∀ k, P k → k=68 ∨ k=120 ∨ ∃ t : ℕ, k=t^6) := by
  constructor
  · intro hr
    exact claim_implies_classification
      (recurrence_implies_claim (first_eleven_of_prefix initial_segment_531442) hr)
  · intro hc
    exact (classification_implies_claim hc).2

end OMA.A070931Work
#print axioms OMA.A070931Work.recurrence_iff_classification
