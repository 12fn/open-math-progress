import Qcount
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma test_size {p u e C : ℕ} (hp : 1 ≤ p) (hu : u ∈ shortlist p)
    (he : 0 < e) (hc : ∀ m : ℕ, m.divisors.card ^ e ≤ C * m) :
    (allTests p u).card^e ≤ C^2*(2*p)^11 := by
  refine (union_power (B:=C*(2*p)^9) he ?_).trans ?_
  · intro w hw
    unfold twoTests
    refine (Nat.pow_le_pow_left card_image_le e).trans ?_
    exact (hc _).trans (Nat.mul_le_mul_left _ (number_size hp hu hw))
  · refine (Nat.mul_le_mul_right _ ((hc _).trans
      (Nat.mul_le_mul_left _ (index_size hu)))).trans_eq ?_
    ring

lemma trial_size {p u e C : ℕ} (hp : 1 ≤ p) (hu : u ∈ shortlist p)
    (he : 0 < e) (hC : 1 ≤ C) (hc : ∀ m : ℕ, m.divisors.card ^ e ≤ C * m) :
    (trial p u).card^e ≤ 2^e*C^2*(2*p)^11 := by
  have hh : max (allTests p u).card 1 ^ e ≤ C^2*(2*p)^11 := by
    rcases le_total 1 (allTests p u).card with h|h
    · rw [max_eq_left h]
      exact test_size hp hu he hc
    · rw [max_eq_right h,one_pow]
      have : 0 < C^2*(2*p)^11 := by positivity
      exact this
  have h : (trial p u).card ≤ 2 * max (allTests p u).card 1 := by
    refine (card_insert_le _ _).trans ?_
    omega
  refine (Nat.pow_le_pow_left h e).trans ?_
  rw [mul_pow,mul_assoc (2^e)]
  exact Nat.mul_le_mul_left _ hh

theorem candidates_bound {j : ℕ} (hj : 0 < j) :
    ∃ B : ℕ, ∀ p : ℕ, 1 ≤ p → (candidates p).card^(5*j) ≤ B*(2*p)^(3*j+11) := by
  have he : 0 < 5*j := by omega
  obtain ⟨C,hC,hc⟩ := FactorCounting.exists_card_divisors_pow_le he
  refine ⟨2^(5*j)*C^2,fun p hp => ?_⟩
  refine (union_power he (s:=shortlist p) (g:=trial p)
    (fun _ hu => trial_size hp hu he hC hc)).trans ?_
  rw [pow_mul]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (short_size p) j)).trans_eq ?_
  rw [← pow_mul,pow_add]
  ring
#print axioms candidates_bound
end OMA.A277312
