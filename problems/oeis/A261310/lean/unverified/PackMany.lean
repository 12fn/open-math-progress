import FastTest
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem diagonal_any {S : Finset ℕ} {f : ℕ → ℕ} {m T : ℕ}
    (hs : S.card=m) (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.gcd (f i) (f j) ≤ T) :
    (∏ i ∈ S, ∏ j ∈ S, Nat.gcd (f i) (f j)) ≤ T^((m-1)*m) * ∏ i ∈ S, f i := by
  have hj (i : ℕ) (hi : i ∈ S) : (∏ j ∈ S, Nat.gcd (f i) (f j)) ≤ T^(m-1)*f i := by
    rw [← prod_erase_mul S _ hi, Nat.gcd_self]
    apply Nat.mul_le_mul_right
    have hx := prod_le_prod' (s:=S.erase i) (fun j hj =>
      hg i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1))
    rwa [prod_const,card_erase_of_mem hi,hs] at hx
  have hv := prod_le_prod' hj
  rwa [prod_mul_distrib,prod_const,hs,← pow_mul] at hv

theorem pack_many {S : Finset ℕ} {f : ℕ → ℕ} {M e m T U : ℕ}
    (hm : M ≠ 0) (hs : S.card=m)
    (hf : ∀ i ∈ S, f i ∣ M) (hu : ∀ i ∈ S, U ≤ f i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.gcd (f i) (f j) ≤ T) :
    U^(m*(2*e)) ≤ M^(e*(e+1))*T^((m-1)*m) := by
  let P := ∏ i ∈ S, f i
  have hp : 0 < P := prod_pos (fun i hi => Nat.pos_of_dvd_of_pos (hf i hi) (Nat.pos_of_ne_zero hm))
  have hprod : P^(2*e+1) ≤ M^(e*(e+1))*(T^((m-1)*m)*P) := by
    have h1 : 0 < ∏ i ∈ S, ∏ j ∈ S, Nat.gcd (f i) (f j) := by
      apply prod_pos
      intro i hi
      apply prod_pos
      intro j _
      exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (hf i hi) (Nat.pos_of_ne_zero hm))
    exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hm) _) h1)
      (common_product e hm hf)).trans (Nat.mul_le_mul_left _ (diagonal_any hs hg))
  have h1 : P^(2*e) ≤ M^(e*(e+1))*T^((m-1)*m) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rwa [mul_assoc,← pow_succ]
  have h2 : U^m ≤ P := by
    have := prod_le_prod' hu
    rwa [prod_const,hs] at this
  rw [pow_mul]
  exact (Nat.pow_le_pow_left h2 _).trans h1

end ZeroSpacing
