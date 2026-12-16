import FifthDigits
namespace RieselBatch

theorem fifth_prime (m s j X K : ℕ) (hm : 2 ≤ m) (ho : m % 2 = 1)
    (hmod : (m+1)%3 = 2) (hnc : ∀ z : ℕ, m+1 ≠ z^3)
    (hx : 1024 ≤ X) (hk0 : 0 < K) (hk : K ≤ X^2)
    (hf : X^321 = 2^(j+2)) (hM : m+1 = (X^321)^3*(K*X^237))
    (ht : loop m s j = 0) : m.Prime := by
  by_contra hn
  obtain ⟨p,q,a,hp,hpq,hmq,h⟩ := trace_factor m s j hm ho ht hn
  rw [← hf] at h
  have hx0 : 0 < X := by omega
  have h4 : 4*(K*X^237) < X^321 := calc
    _ ≤ 4*(X^2*X^237) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
    _ = 4*X^239 := by ring
    _ < _ := spare _ _ _ _ (by omega) (by decide)
  obtain ⟨b,d,ha,hb,hd,hc,hs⟩ := factor_digits _ _ _ _ _ _ (by positivity) h4
    hp hpq hmq hmod hnc hM h
  obtain ⟨hdb,hb3⟩ := fifth_bounds X K a b d hx hk ha hd hc hs
  by_cases hd2 : 2*d^2 < X^237
  · obtain ⟨he,he'⟩ := small_mod (X^321) (X^237) K a b d
      (pow_dvd_pow _ (by decide)) hc hb hs hd2 hb3
    rw [hf] at he h4
    have := Nat.mul_le_mul_left a hb
    exact cube_square a b d j ha hb he he' (by omega)
  · rw [show X^321=X^84*X^237 by ring] at hs
    obtain ⟨E,he,he',hcong⟩ := fifth_cong (X^84) (X^237) K a b d hc hs (by omega)
    obtain ⟨hb',hp'⟩ := fifth_product X b d E hx (by omega) hdb he'
    rcases le_or_gt b (X^9) with hb9|hb9
    · exact fifth_small X K b E hx hk hb he hp' hcong hb9
    · exact fifth_large X K b E hx hk0 hk hb he hb' hp' hcong hb9

end RieselBatch
#print axioms RieselBatch.fifth_prime
