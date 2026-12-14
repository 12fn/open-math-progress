import Counting

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace FourPositiveCubes

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/proofs/oeis-a274334.R1.H2.lean (via LTS Wiki)
private def extraWitnesses : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (2059, 1, 1, 294, 2057),
  (2209, 146, 151, 373, 2205),
  (2726, 145, 812, 1247, 2610),
  (2867, 99, 104, 1086, 2814),
  (3337, 35, 73, 669, 3328),
  (3364, 609, 1392, 1740, 3103),
  (3538, 783, 841, 2726, 2842),
  (3721, 30, 153, 2823, 3073),
  (4118, 203, 464, 1914, 3973),
  (4331, 125, 189, 1000, 4313),
  (5041, 59, 165, 3025, 4648) ]

private def extra (k : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (extraWitnesses.find? (fun v => v.1 == k)).getD (0,0,0,0,0)

private def extraValid (k : ℕ) : Prop :=
  let (_,w,x,y,z) := extra k
  0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ k^3=w^3+x^3+y^3+z^3

private instance (k : ℕ) : Decidable (extraValid k) := by
  unfold extraValid
  infer_instance

private theorem extra_valid :
    ∀ a ∈ exceptions, ∀ b ∈ exceptions, 2000 < a*b → extraValid (a*b) := by
  decide +kernel

theorem exceptional_products (a b : ℕ) (ha : a ∈ exceptions)
    (hb : b ∈ exceptions) (hab : 72 ≤ a*b) : IsTerm (a*b) := by
  by_cases hs : a*b ≤ 2000
  · apply terms_through_2000 (a*b) hs
    simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  · have h := extra_valid a ha b hb (by omega)
    exact ⟨(extra (a*b)).2.1, (extra (a*b)).2.2.1,
      (extra (a*b)).2.2.2.1, (extra (a*b)).2.2.2.2, h⟩

def LargePrimeCase : Prop := ∀ p : ℕ, p.Prime → 2000 < p → IsTerm p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a274334.R1.lean#L45-L63 (via LTS Wiki)
theorem all_terms_of_large_primes (H : LargePrimeCase) : ∀ k : ℕ, 72 ≤ k → IsTerm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hs : k ≤ 2000
    · apply terms_through_2000 k hs
      simp only [exceptions, Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    by_cases hp : k.Prime
    · exact H k hp (by omega)
    have hk2 : 2 ≤ k := by omega
    have hkp : k ≠ 1 := by omega
    let p := k.minFac
    let b := k / k.minFac
    have hpp : p.Prime := Nat.minFac_prime hkp
    have he : k = p*b := (Nat.mul_div_cancel' (Nat.minFac_dvd k)).symm
    have hpb : p ≤ b := Nat.minFac_le_div (by omega) hp
    have hbk : b < k := Nat.div_lt_self (by omega) hpp.one_lt
    have hp2 := hpp.two_le
    by_cases hb72 : 72 ≤ b
    · rw [he, mul_comm]
      exact isTerm_mul (ih b hbk hb72) hpp.pos
    by_cases hbE : b ∈ exceptions
    · by_cases hpE : p ∈ exceptions
      · rw [he]
        exact exceptional_products p b hpE hbE (by omega)
      · rw [he]
        exact isTerm_mul (terms_through_2000 p (by omega) hpE) (by omega)
    · rw [he, mul_comm]
      exact isTerm_mul (terms_through_2000 b (by omega) hbE) hpp.pos

-- The counting argument follows the proved reduction, with its finite hypotheses discharged.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a274334.R1.lean#L65-L84 (via LTS Wiki)
theorem enumeration_of_large_primes (H : LargePrimeCase) :
    ∀ n : ℕ, 50 < n → a n = n + 21 := by
  intro n hn
  classical
  have hall := all_terms_of_large_primes H
  have h72 : Nat.count IsTerm 72 = 50 := by
    simpa using count_through_2000 72 (by decide) (by decide)
  have hcount : ∀ j : ℕ, Nat.count IsTerm (72 + j) = 50 + j := by
    intro j
    induction j with
    | zero => simpa using h72
    | succ j ih =>
      rw [← add_assoc, Nat.count_succ, ih, if_pos (hall _ (by omega)), add_assoc]
  have key := Nat.nth_count (p := IsTerm) (hall (72 + (n - 51)) (by omega))
  rw [hcount] at key
  rw [a, show n - 1 = 50 + (n - 51) by omega, key]
  omega

theorem enumeration_iff_large_prime_case :
    (∀ n : ℕ, 50 < n → a n = n + 21) ↔ LargePrimeCase := by
  constructor
  · intro h p hp hbound
    exact enumeration_implies_all_terms h p (by omega)
  · exact enumeration_of_large_primes

end FourPositiveCubes
