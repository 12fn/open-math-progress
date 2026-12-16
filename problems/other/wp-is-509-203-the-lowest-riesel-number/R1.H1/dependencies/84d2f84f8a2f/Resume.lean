import SeedTail
namespace RieselBatch

theorem resume_end (k n B : ℕ) (l r : List ℕ) (a b : ℕ)
    (hl : Chain k n B l a) (hr : Chain k n B r b)
    (he : atIndex l a = atIndex r 0)
    (e : (1 ≤ k ∧ k < 509203) ∧ 60 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧ (a+b)*B ≤ depth n ∧
        wide k n (atIndex r b) (depth n-(a+b)*B) = 0) : Success k := by
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.2.1; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply cube_ok k n (atIndex l 0) e.1 e.2.1 e.2.2.1
  unfold Chain at hl hr
  have hj : fast k n (atIndex l 0) ((a+b)*B) = atIndex r b := by
    rw [Nat.add_mul, fast_add, hl, he, hr]
  rw [← Nat.add_sub_of_le e.2.2.2.1, fast_add, hj, ← wide_eq _ _ _ _ (by omega)]
  exact e.2.2.2.2

end RieselBatch
#print axioms RieselBatch.resume_end
