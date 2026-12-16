import DescPrime
namespace RieselBatch

theorem quarter_ok (k n s u : ℕ) (hk : 1 ≤ k ∧ k < 509203)
    (hn : 100000 ≤ n ∧ n ≤ 24000000) (hr : (k*2^(n%2))%3=2)
    (hnc : u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3)
    (h : fast k n s (quarter n)=0) : Success k := by
  let r := quarter n+2
  let v := n-3*r
  let t := r-v
  have ht : 20001 ≤ t := by unfold t v r quarter; omega
  have hv : v ≤ 6000000 := by unfold v r quarter; omega
  have he : t+v=r := by unfold t v r quarter; omega
  have hn' : r*3+v=n := by unfold v r quarter; omega
  obtain ⟨h4,hs,hl⟩ := desc_sizes k t v hk.2 ht hv
  have h2 : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, desc_prime _ _ _ (2^t) (2^v) k 320 (by omega) ?_ ?_ ?_
    ⟨_,rfl⟩ ⟨_,rfl⟩ hk.1 h4 (by rw [← pow_add,he]) ?_ hs hl h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · rw [Nat.sub_add_cancel (by omega), mod_three, hr]
  · rw [Nat.sub_add_cancel (by omega)]
    exact between_cubes k n u hnc
  · rw [Nat.sub_add_cancel (by omega),← pow_add, he,← pow_mul,
        mul_left_comm _ k, ← pow_add,hn']

theorem quarter_end (k n u j y : ℕ) (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ (100000 ≤ n ∧ n ≤ 24000000) ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ quarter n ∧
         wide k n y (quarter n-j) = 0) : Success k := by
  obtain ⟨s,hs⟩ := h
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.2.1.1; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply quarter_ok k n s u e.1 e.2.1 e.2.2.1 e.2.2.2.1
  rw [← Nat.add_sub_of_le e.2.2.2.2.1, fast_add, hs, ← wide_eq _ _ _ _ (by omega)]
  exact e.2.2.2.2.2

def trim (k n y : ℕ) := turns k n (finalDepth n-quarter n) y

end RieselBatch
#print axioms RieselBatch.quarter_ok
#print axioms RieselBatch.quarter_end
