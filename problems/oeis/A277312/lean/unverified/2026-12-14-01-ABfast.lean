import ABunits
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def Fast (R p : ℕ) := ∀ k < p^2, k-carmichael k=p → (R+1)^2*(k-p+1) ≤ k

lemma fast_factor {R : ℕ} (hr : 80 ≤ R) : 2*(R+1)^2 ≤ 2^(R/4) := by
  have h : ∀ n : ℕ, 20 ≤ n → 2*(4*n+4)^2 ≤ 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith
  exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : R+1 ≤ 4*(R/4)+4) 2))
    (h _ (by omega))

lemma fast_regular : Regular Fast := by
  apply (many_regular {2} (by simp [Nat.prime_two])).imp
  filter_upwards [eventually_ge_atTop 80] with R hr p hp he h k hk hkp
  have hv := level_ge R
  have hvp := scale_prime he (by omega)
  obtain ⟨hpk,ho,hsq,_⟩ := witness_shape hp (by omega) hk hkp
  have h2 := h k hk hkp 2 (by simp)
  have hc : cnt 2 k ≤ k.primeFactors.card := card_filter_le _ _
  have hm := lam_many (R:=R/4) (by omega : 2 < k) ho hsq (by omega)
  have hl := lam_pos (by omega : 0 < k)
  calc
    _ ≤ (R+1)^2*(2*carmichael k) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(R+1)^2*carmichael k := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (fast_factor hr)).trans hm.le
#print axioms fast_regular

end OMA.A277312
