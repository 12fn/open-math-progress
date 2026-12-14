import Stride
open Finset OMA.S_oeis_a268298
namespace A268298

lemma stride_front {p b W u t n m : ℕ} (hp : 1 < p) (hu : 0 < u) (hn : 2 ≤ u*n)
    (ht : t=3^(b+4)) (hl : p^(u*n-1) ≤ 3^b) (hm : m ∣ 243)
    (hw : ∀ i, 0 < i → i < n → i ∣ W)
    (h0 : ∀ i, 0 < i → i < u*n → ¬u ∣ i →
      G (t*p^(u*n-i)) (p^i)*((↑(p^u : ℕ) : ℤ)^W-1) ≡ 0 [ZMOD (t:ℤ)*m]) :
    inner p (u*n-2) t 1 * ((↑(p^u : ℕ) : ℤ)^W-1) ≡
      -((t:ℤ)*(∑ j ∈ range (n-1),(↑(p^u : ℕ) : ℤ)^(n-(j+1))*geoWeight (p^u) W (j+1)))
        [ZMOD (t:ℤ)*m] := by
  rw [stride_inner hn,sum_mul,mul_sum,← sum_neg_distrib]
  apply (stride_sum (f:=fun i => G (t*p^(u*n-i)) (p^i)*((↑(p^u : ℕ) : ℤ)^W-1)) hu rfl h0).trans
  apply Int.ModEq.sum
  intro j hj
  have h := mem_range.mp hj
  exact (stride_geo_term hp hu ht h (hw _ (by omega) (by omega)) hl).of_dvd
    (mul_dvd_mul_left _ (by exact_mod_cast hm : (m:ℤ) ∣ 243))

lemma stride_cancel {t D S V F' z : ℤ} (ht : t ≠ 0)
    (h1 : F'*D ≡ -(t*S) [ZMOD t*z]) (h2 : F'*D ≡ t*V [ZMOD t*z]) :
    S+V ≡ 0 [ZMOD z] := by
  apply Int.ModEq.mul_left_cancel' ht
  have h := (h2.symm.trans h1).add_left (t*S)
  rwa [← mul_add,add_neg_cancel,← mul_zero t] at h
#print axioms stride_front

lemma top_fine {p r k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 2 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    ∃ b : ℕ, 3^(k+1)=3^(b+4) ∧ p^(r-1) ≤ 3^b ∧ 27*(p^r+1-3^(k+1)) ≤ 3^(k+1) := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rwa [hmin]) hl he).2
  have hr' : p^(r-1)*p=p^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [hmin,Nat.div_eq_of_eq_mul_left hp.pos hr'.symm] at hu
  have h1 := Nat.mul_le_mul_left (p^(r-1)) hp'
  rw [hr'] at h1
  have hpos := pow_pos hp.pos (r-1)
  have ht : 81*p^(r-1) ≤ 3^(k+1) := by omega
  have hk : 4 ≤ k+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k+1 ≤ 3)
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 4] at hb
  exact ⟨b,by rw [hb],by rw [hb,pow_add 3 b] at ht;omega,by omega⟩

lemma stride_result {p k n u W m : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hu : 0 < u) (hn : 2 ≤ u*n) (hl : 2*p^(u*n)<3*3^(k+1))
    (hw : ∀ i, 0 < i → i < n → i ∣ W) (hwn : 2*n ∣ W) (hd : 9 ∣ W/(2*n))
    (hm : m ∣ 243)
    (h0 : ∀ i, 0 < i → i < u*n → ¬u ∣ i →
      G (3^(k+1)*p^(u*n-i)) (p^i)*((↑(p^u : ℕ) : ℤ)^W-1) ≡ 0 [ZMOD (↑(3^(k+1):ℕ):ℤ)*m])
    (he : a (3^k*p^(u*n))=1) : geoOddExact (p^u) W n ≡ 0 [ZMOD (m:ℤ)] := by
  obtain ⟨b,hb,hs,he'⟩ := top_fine hp hp' hn hl he
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hf := stride_front hp.one_lt hu hn hb hs hm hw h0
  have hi := inner_endpoint (r:=u*n-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel hn])
  rw [Nat.sub_add_cancel hn] at hi
  rw [hi.2,pow_mul p u] at hf
  rw [pow_mul p u] at hi he'
  have hh := geo_odd_end (p:=p^u) (b:=b+1) (t:=3^(k+1))
    hb (by omega : 3^(k+1) ≤ (p^u)^n+1) he'
    (fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)) hwn hd
  exact stride_cancel (by positivity) hf (hh.of_dvd
    (mul_dvd_mul_left _ (by exact_mod_cast hm : (m:ℤ) ∣ 243)))
#print axioms stride_result
