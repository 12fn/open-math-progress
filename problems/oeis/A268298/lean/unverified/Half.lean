import Second
open Finset OMA.S_oeis_a268298
namespace A268298

lemma interior_half {p t s r : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hs : 0 < s) (hr : 2*s ≤ r+3) (L : ℕ) :
    (p:ℤ)^s ∣ interior p r t L := by
  have hp0 := hp.pos
  apply Finset.dvd_sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  apply Finset.dvd_sum
  intro j hj
  apply Int.modEq_zero_iff_dvd.mp
  by_cases h : s ≤ r-j+1
  · exact G_both hp hs (dvd_mul_of_dvd_right (pow_dvd_pow _ h) _)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) (by positivity) (by positivity)
  · rw [G_swap,Int.modEq_zero_iff_dvd,dvd_neg]
    exact Int.modEq_zero_iff_dvd.mp (G_both hp hs
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : s ≤ j+1)) _)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) (by positivity) (by positivity))

theorem endpoint_half {p k L s r : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^(r+2)) (hs : 0 < s) (hr : 2*s ≤ r+3)
    (he : a (3^k*(L*p^(r+2))) = 1) :
    (p:ℤ)^s ∣ boundary p (r+2) (3^(k+1)) L := by
  have h := split_boundary (k:=k) hp hc hL r h3
  rw [he,sub_self] at h
  exact (dvd_add_right (interior_half hp (by positivity : 0 < 3^(k+1)) hs hr L)).mp
    (by rw [← h];exact dvd_zero _)
#print axioms endpoint_half
