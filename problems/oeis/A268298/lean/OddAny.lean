import AnyLength
open Finset OMA.S_oeis_a268298
namespace A268298

theorem odd_any_length {k M L R A B s : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (hm : L*R=M) (hA : 0 < A) (hB : 0 < B)
    (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*s+1) (he : a (3^k*M)=1) :
    A^(s+1) < 9*3^(k+1)*R*B^s := by
  obtain ⟨i,j,hij,hi,hj⟩ := any_length_window hM h3 hm h he
  have ht : 0 < 3^(k+1) := by positivity
  rcases le_or_gt i s with h|h
  · have h0 := Nat.pow_le_pow_right hA (by omega : s+1 ≤ j)
    have h1 := Nat.pow_le_pow_right hB h
    exact (h0.trans (Nat.le_mul_of_pos_left _ ht)).trans_lt (hj.trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul_right R (Nat.le_mul_of_pos_right _ ht)) h1))
  exact (Nat.pow_le_pow_right hA h).trans_lt (hi.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by omega))))
#print axioms odd_any_length
