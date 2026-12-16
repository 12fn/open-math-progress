import D5Bound
namespace RieselBatch

theorem digit_ok (k n s u : ℕ) (hk : 1 ≤ k ∧ k < 509203)
    (hn : digitFits k n = true) (hr : (k*2^(n%2))%3=2)
    (hnc : u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3)
    (h : fast k n s (digitDepth k n)=0) : Success k := by
  let r := digitDepth k n+2
  let v := n-3*r
  let t := 4*r-n
  obtain ⟨hL,hR,h4,hc,hd,hs,hl,hq,hw⟩ := digit_sizes k n hn
  have he : t+v=r := by unfold t v r; omega
  have hn' : r*3+v=n := by unfold v r; omega
  have h2 : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  rw [fast_eq _ _ _ _ h3] at h
  refine ⟨n, by omega, digit_prime _ _ _ (2^t) (2^v) k (smallLength k n) (largeLength k n) (by omega) ?_ ?_ ?_
    ⟨_,rfl⟩ ⟨_,rfl⟩ hk.1 h4 (by rw [← pow_add,he]) ?_ hc hd hs hl hq hw h⟩
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · rw [Nat.sub_add_cancel (by omega), mod_three, hr]
  · rw [Nat.sub_add_cancel (by omega)]
    exact between_cubes k n u hnc
  · rw [Nat.sub_add_cancel (by omega),← pow_add, he,← pow_mul,
        mul_left_comm _ k, ← pow_add,hn']

theorem digit_end (k n u j y : ℕ) (h : Reach k n j y)
    (e : (1 ≤ k ∧ k < 509203) ∧ (digitFits k n = true) ∧ (k*2^(n%2))%3 = 2 ∧
         (u^3 < k*2^(n%3) ∧ k*2^(n%3) < (u+1)^3) ∧ j ≤ digitDepth k n ∧
         wide k n y (digitDepth k n-j) = 0) : Success k := by
  obtain ⟨s,hs⟩ := h
  have hmin := (digit_sizes k n e.2.1).1
  have hpow : 2^2 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.mul_le_mul_right (2^n) e.1.1
  apply digit_ok k n s u e.1 e.2.1 e.2.2.1 e.2.2.2.1
  rw [← Nat.add_sub_of_le e.2.2.2.2.1, fast_add, hs, ← wide_eq _ _ _ _ (by omega)]
  exact e.2.2.2.2.2

def digitStart (k n y : ℕ) := turns k n (finalDepth n-digitDepth k n) y

end RieselBatch
#print axioms RieselBatch.digit_ok
#print axioms RieselBatch.digit_end
