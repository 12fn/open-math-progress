import FourthOk
namespace RieselBatch

def Reach (k n j y : ℕ) : Prop := ∃ s, fast k n s j = y

theorem reach_start {k n y} : Reach k n 0 y := ⟨y, rfl⟩

theorem reach_append {k n j y B l i}
    (h : Reach k n j y) (hc : Chain k n B l i) (hy : atIndex l 0 = y) :
    Reach k n (j+i*B) (atIndex l i) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,by rw [fast_add,hs,← hy]; exact hc⟩

theorem reach_end (k n u j y : ℕ) (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ 200 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ shortDepth n ∧
         wide k n y (shortDepth n-j) = 0) : Success k := by
  obtain ⟨s,hs⟩ := h
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.2.1; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply fourth_ok k n s u e.1 e.2.1 e.2.2.1 e.2.2.2.1
  rw [← Nat.add_sub_of_le e.2.2.2.2.1, fast_add, hs, ← wide_eq _ _ _ _ (by omega)]
  exact e.2.2.2.2.2

def later (k n y : ℕ) :=
  advance k n ((1 <<< n)-1) ((k <<< n)-1) (depth n-shortDepth n) y

end RieselBatch
#print axioms RieselBatch.reach_start
#print axioms RieselBatch.reach_append
#print axioms RieselBatch.reach_end
