import Big
import Obstruct

namespace A282161
open OMA.S_oeis_a282161
open scoped NumberTheorySymbols

lemma many_goal {n : ℕ} (h : 1 < a n) : GoalAt n :=
  ⟨by omega,fun e => False.elim (by omega)⟩

theorem below (n : ℕ) (hn : 0 < n) (hu : n < 8388608) : GoalAt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact scale_goal (ih m (by omega) (by omega) (by omega))
    by_cases hh : Hard n
    · by_cases hs : n ∈ seeds
      · exact seed_goal hs
      exact many_goal (Check.big_interval hh hs hu)
    exact easy_goal hn hd hh

lemma not_seed {n : ℕ} (hn : 8388608 ≤ n) : n ∉ seeds := by
  simp [seeds]; omega

theorem tail_iff :
    (∀ n : ℕ, 0 < n → GoalAt n) ↔ (∀ n ≥ 8388608, Hard n → 1 < a n) := by
  rw [equivalence]
  constructor
  · intro h n hn hh
    rw [count_codes hh]
    exact (Set.one_lt_ncard (finite_codes hh)).mpr (h n hh (not_seed hn))
  · intro h n hh hs
    apply (Set.one_lt_ncard (finite_codes hh)).mp
    rw [← count_codes hh]
    by_cases hn : n < 8388608
    · exact Check.big_interval hh hs hn
    exact h n (by omega) hh

def Test (n t D k : ℕ) : Prop :=
  Admissible t D ∧ 5*t^4+D^2+9*k=5*n ∧ 3*D^2 ≤ k ∧ 0 < k

lemma two_bad_primes {q : ℕ} (hq : Squarefree q) (hj : J(-5 | q) = 1)
    (hb : ¬Root q) : ∃ p r : ℕ, Inert p ∧ Inert r ∧ p ≠ r ∧ p*r ∣ q := by
  obtain ⟨p,hp,hd⟩ : ∃ p : ℕ, Inert p ∧ p ∣ q := by
    by_contra! h
    obtain ⟨x,hx⟩ := squarefree_root q hq h
    exact hb ⟨x,by exact_mod_cast hx⟩
  obtain ⟨m,rfl⟩ := hd
  have hm := hq.of_mul_right.ne_zero
  rw [jacobiSym.mul_right' _ hp.1.ne_zero hm,hp.2] at hj
  obtain ⟨r,hr,hrm,he⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (show J(-5 | m) = -1 by linarith)
  refine ⟨p,r,hp,⟨hr,he⟩,?_,Nat.mul_dvd_mul_left p hrm⟩
  rintro rfl
  exact hp.1.coprime_iff_not_dvd.mp (Nat.squarefree_mul_iff.mp hq).1 hrm

def Blocked (k : ℕ) : Prop := ∃ g q p r : ℕ, k=g^2*q ∧ Squarefree q ∧
    Inert p ∧ Inert r ∧ p ≠ r ∧ p*r ∣ q

lemma must_be_blocked {n : ℕ} (hh : Hard n) (ha : a n ≤ 1)
    {t D k : ℕ} (ht : Test n t D k) : Blocked k := by
  obtain ⟨hp,he,hb,hk⟩ := ht
  have hj := k_symbol hh hp he
  obtain ⟨q,g,rfl,hq⟩ := Nat.sq_mul_squarefree k
  have hqj : J(-5 | q) = 1 := by
    have hg : g ≠ 0 := by intro e; simp [e] at hk
    rw [jacobiSym.mul_right' _ (pow_ne_zero _ hg) hq.ne_zero,jacobiSym.pow_right] at hj
    rcases jacobiSym.trichotomy (-5) g with h|h|h
    · simp [h] at hj
    · simpa [h] using hj
    · simpa [h] using hj
  have hnr : ¬Root q := by
    intro h
    exact (not_lt_of_ge ha) (sufficient hh hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 he hb
      ⟨g,q,mul_comm _ _,h⟩)
  obtain ⟨p,r,h⟩ := two_bad_primes hq hqj hnr
  exact ⟨g,q,p,r,rfl,hq,h⟩

theorem reduce_to_blocked
    (h : ∀ n ≥ 8388608, Hard n →
      (∀ t D k, Test n t D k → Blocked k) → 1 < a n) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply tail_iff.mpr
  intro n hn hh
  by_contra! ha
  exact (not_lt_of_ge ha) (h n hn hh (fun _ _ _ => must_be_blocked hh ha))

end A282161
