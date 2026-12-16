import FourthPrime
namespace RieselBatch

theorem fourth_ok (k n s u : ℕ) (hk : 1 ≤ k ∧ k < 509203) (hn : 200 ≤ n)
    (hr : (k*2^(n%2))%3 = 2)
    (hnc : u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3)
    (h : fast k n s (shortDepth n) = 0) : Success k := by
  let r := shortDepth n + 2
  let v := n-3*r
  have hv : v+3*r = n := by unfold v r shortDepth; omega
  have hα : 40+v < r := by unfold v r shortDepth; omega
  have hβ : 82+3*v < 2*r := by unfold v r shortDepth; omega
  have ⟨h₁,h₂⟩ := size_bounds k v r hk.2 hα hβ
  have h2 : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, fourth_prime _ _ _ (2^v) k (by omega) ?_ ?_ ?_
    (by positivity) (pow_dvd_pow _ (show v ≤ r by omega)) hk.1 h₁ h₂ ?_ h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · rw [Nat.sub_add_cancel (by omega), mod_three, hr]
  · rw [Nat.sub_add_cancel (by omega)]
    exact between_cubes k n u hnc
  · rw [Nat.sub_add_cancel (by omega), mul_comm _ (k*2^v), mul_assoc, ← pow_mul,
      ← pow_add, show v+(shortDepth n+2)*3 = n by change v+r*3=n; omega]

end RieselBatch
#print axioms RieselBatch.fourth_ok
