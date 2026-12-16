import FifthPrime
namespace RieselBatch

def finalDepth (n : ℕ) := 321*(n/1200)-2

theorem fifth_ok (k n s u : ℕ) (hk : 1 ≤ k ∧ k < 509203) (hn : 732000 ≤ n)
    (hr : (k*2^(n%2))%3 = 2)
    (hnc : u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3)
    (h : fast k n s (finalDepth n) = 0) : Success k := by
  let X := 2^(n/1200)
  let K := k*2^(n%1200)
  have hx : 1024 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ n/1200 by omega)
  have hk0 := hk.1
  have hk' : K ≤ X^2 := calc
    _ ≤ 2^19*2^(n%1200) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by
      unfold X
      rw [← pow_add, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have hf : X^321 = 2^(finalDepth n+2) := by
    unfold X finalDepth
    rw [← pow_mul]
    congr 1
    omega
  have h2 : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, fifth_prime _ _ _ X K (by omega) ?_ ?_ ?_ hx
    (by unfold K; positivity) hk' hf ?_ h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · rw [Nat.sub_add_cancel (by omega), mod_three, hr]
  · rw [Nat.sub_add_cancel (by omega)]
    exact between_cubes k n u hnc
  · rw [Nat.sub_add_cancel (by omega),
        show (X^321)^3*(K*X^237) = K*X^1200 by ring]
    unfold K X
    rw [mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div' n 1200]

theorem final_end (k n u j y : ℕ) (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ 732000 ≤ n ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ finalDepth n ∧
         wide k n y (finalDepth n-j) = 0) : Success k := by
  obtain ⟨s,hs⟩ := h
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by have := e.2.1; omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply fifth_ok k n s u e.1 e.2.1 e.2.2.1 e.2.2.2.1
  rw [← Nat.add_sub_of_le e.2.2.2.2.1, fast_add, hs, ← wide_eq _ _ _ _ (by omega)]
  exact e.2.2.2.2.2

end RieselBatch
#print axioms RieselBatch.fifth_ok
#print axioms RieselBatch.final_end
