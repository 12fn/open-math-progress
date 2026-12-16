import CubePrime
namespace RieselBatch
def points (k n B j t : ℕ) : List ℕ :=
  let gen := advance k n (2^n-1) (k*2^n-1)
  let s := gen (n-2-depth n) (start k n t)
  let rec go : ℕ → ℕ → List ℕ
    | 0, x => [x]
    | i+1, x => x :: go i (gen B x)
  go j s

theorem prove_third (k n B : ℕ) (l : List ℕ) (i : ℕ)
    (h : Chain k n B l i)
    (e : (1 ≤ k ∧ k < 509203) ∧ 60 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧ i*B ≤ depth n ∧
        fast k n (atIndex l i) (depth n-i*B) = 0) : Success k := by
  apply cube_ok k n (atIndex l 0) e.1 e.2.1 e.2.2.1
  unfold Chain at h
  rw [← Nat.add_sub_of_le e.2.2.2.1, fast_add, h, e.2.2.2.2]

end RieselBatch
#print axioms RieselBatch.prove_third
