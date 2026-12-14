import Mathlib

namespace OMA.S_oeis_a305875

-- The definitions below are copied verbatim from the target statement.
def HasRun (n m : ℕ) : Prop :=
  ∃ i j : ℕ, m ≤ j + 1 ∧ ∀ k : ℕ, k < m →
    Nat.nth Nat.Prime (i + k) + Nat.nth Nat.Prime (j - k) = 2 * n

open Classical in
noncomputable def a (n : ℕ) : ℕ :=
  Nat.findGreatest (fun m => HasRun n m) n


lemma hasRun_downward {n m l : ℕ} (h : HasRun n m) (hl : l ≤ m) : HasRun n l := by
  obtain ⟨i, j, hm, h⟩ := h
  exact ⟨i, j, hl.trans hm, fun k hk => h k (lt_of_lt_of_le hk hl)⟩

lemma a_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    a n = 1 ↔ HasRun n 1 ∧ ¬ HasRun n 2 := by
  classical
  unfold a
  rw [Nat.findGreatest_eq_iff]
  constructor
  · intro h
    exact ⟨h.2.1 (by decide), h.2.2 (by decide) hn⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun _ => h1, ?_⟩
    intro m hm _ hrun
    exact h2 (hasRun_downward hrun (by omega))

lemma hasRun_one_of_prime {p : ℕ} (hp : p.Prime) : HasRun p 1 := by
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
  refine ⟨i, i, by omega, ?_⟩
  intro k hk
  have : k = 0 := by omega
  subst k
  simp [hi, two_mul]

lemma hasRun_two_distinct {n : ℕ} (h : HasRun n 2) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * n := by
  obtain ⟨i, j, hj, h⟩ := h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  simp only [Nat.add_zero, Nat.sub_zero] at h0
  by_cases heq : Nat.nth Nat.Prime i = Nat.nth Nat.Prime j
  · refine ⟨Nat.nth Nat.Prime (i+1), Nat.nth Nat.Prime (j-1),
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _, ?_, h1⟩
    have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    intro hsame
    omega
  · exact ⟨Nat.nth Nat.Prime i, Nat.nth Nat.Prime j,
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _, heq, h0⟩

lemma finite_singletons_implies_eventual_distinct_goldbach_at_primes
    (hfinite : {n : ℕ | a n = 1}.Finite) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  obtain ⟨B, hB⟩ := hfinite.bddAbove
  refine ⟨B, ?_⟩
  intro p hpB hp
  apply hasRun_two_distinct
  by_contra h2
  have h1 := (a_eq_one_iff hp.two_le).mpr ⟨hasRun_one_of_prime hp, h2⟩
  have hle : p ≤ B := hB h1
  omega

lemma target_implies_eventual_distinct_goldbach_at_primes
    (hcount : {n : ℕ | a n = 1}.ncard = 392) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q + r = 2 * p := by
  apply finite_singletons_implies_eventual_distinct_goldbach_at_primes
  exact Set.finite_of_ncard_ne_zero (by omega)

lemma hasRun_four_two : HasRun 4 2 := by
  refine ⟨1, 2, by decide, ?_⟩
  intro k hk
  interval_cases k <;> norm_num

lemma not_hasRun_four_three : ¬ HasRun 4 3 := by
  rintro ⟨i, j, hj, h⟩
  have h0 := h 0 (by decide)
  have h2 := h 2 (by decide)
  simp only [Nat.add_zero, Nat.sub_zero] at h0
  have low_i : 2 ≤ Nat.nth Nat.Prime i :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).two_le
  have low_j : 2 ≤ Nat.nth Nat.Prime j :=
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j).two_le
  have hi : i < 3 := by
    by_contra hn
    have hle : Nat.nth Nat.Prime 3 ≤ Nat.nth Nat.Prime i :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    norm_num at hle
    omega
  have hj' : j < 3 := by
    by_contra hn
    have hle : Nat.nth Nat.Prime 3 ≤ Nat.nth Nat.Prime j :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    norm_num at hle
    omega
  interval_cases i <;> interval_cases j <;> norm_num at *

lemma a_four_eq_two : a 4 = 2 := by
  classical
  unfold a
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨by decide, fun _ => hasRun_four_two, ?_⟩
  intro m hm _ hrun
  exact not_hasRun_four_three (hasRun_downward hrun (by omega))

lemma midpoint_of_distinct_goldbach {p q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) (hsum : q+r = 2*p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p-k).Prime ∧ (p+k).Prime := by
  have hqpos := hq.pos
  have hrpos := hr.pos
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨p-q, by omega, by omega, ?_, ?_⟩
    · convert hq using 1
      omega
    · convert hr using 1
      omega
  · refine ⟨p-r, by omega, by omega, ?_, ?_⟩
    · convert hr using 1
      omega
    · convert hq using 1
      omega

lemma target_implies_eventual_prime_midpoints
    (hcount : {n : ℕ | a n = 1}.ncard = 392) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
      ∃ k : ℕ, 0 < k ∧ k < p ∧ (p-k).Prime ∧ (p+k).Prime := by
  obtain ⟨B, hB⟩ := target_implies_eventual_distinct_goldbach_at_primes hcount
  refine ⟨B, ?_⟩
  intro p hpB hp
  obtain ⟨q, r, hq, hr, hne, hsum⟩ := hB p hpB hp
  exact midpoint_of_distinct_goldbach hq hr hne hsum

end OMA.S_oeis_a305875

