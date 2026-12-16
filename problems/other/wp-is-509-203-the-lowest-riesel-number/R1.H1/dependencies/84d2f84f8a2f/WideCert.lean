import Wide
namespace RieselBatch

theorem wide_step {k n B l i} (h : Chain k n B l i)
    (e : (1 ≤ k ∧ 60 ≤ n) ∧ wide k n (atIndex l i) B = atIndex l (i+1)) :
    Chain k n B l (i+1) := by
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.1.2; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply next_point h
  rw [← wide_eq _ _ _ _ (by omega)]
  exact e.2

theorem wide_end (k n B : ℕ) (l : List ℕ) (i : ℕ)
    (h : Chain k n B l i)
    (e : (1 ≤ k ∧ k < 509203) ∧ 60 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧ i*B ≤ depth n ∧
        wide k n (atIndex l i) (depth n-i*B) = 0) : Success k := by
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.2.1; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply prove_third k n B l i h
  rw [wide_eq _ _ _ _ (by omega)] at e
  exact e

end RieselBatch
#print axioms RieselBatch.wide_end
