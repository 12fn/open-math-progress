import Proposed
namespace RieselBatch

theorem unit_divisor_bound (T U z H B K : ℕ) (hK : Nat.Coprime T K)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hh : 0 < H) (hb : 0 < B) (hz : T ≤ z) (hs : H*B < T)
    (hc : z ≡ B*K [MOD T]) (hd : z ∣ H*U) : False := by
  let g := z.gcd U
  have hg : g ∣ T := by
    have hcmp : g ∣ T ∨ T ∣ g := by
      obtain ⟨e, he⟩ := ht
      obtain ⟨d, hd'⟩ := hu
      have hg' : g ∣ 2^d := hd' ▸ Nat.gcd_dvd_right z U
      obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg'
      rw [he,hv]
      exact (le_total v e).imp (pow_dvd_pow _) (pow_dvd_pow _)
    rcases hcmp with h | h
    · exact h
    · have hm := (hc.dvd_iff (dvd_refl T)).mp (h.trans (Nat.gcd_dvd_left _ _))
      have := Nat.le_of_dvd hb (hK.dvd_of_dvd_mul_right hm)
      have := Nat.le_mul_of_pos_left B hh
      omega
  have hgb : g ∣ B :=
    (Nat.Coprime.of_dvd_left hg hK).dvd_of_dvd_mul_right
      ((hc.dvd_iff hg).mp (Nat.gcd_dvd_left _ _))
  have hgl : g ≤ B := Nat.le_of_dvd hb hgb
  have hgp : 0 < z.gcd U := Nat.gcd_pos_of_pos_left _ (by omega)
  have hz' : z / g ∣ H := by
    apply (Nat.coprime_div_gcd_div_gcd hgp).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right hgp
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), mul_assoc,
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact hd
  have h := Nat.mul_le_mul (Nat.le_of_dvd hh hz') hgl
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at h
  omega

theorem pow_two_divisor_bound (T U z H B : ℕ)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hh : 0 < H) (hb : 0 < B) (hz : T ≤ z) (hs : H*B < T)
    (hc : z ≡ B [MOD T]) (hd : z ∣ H*U) : False := by
  exact unit_divisor_bound T U z H B 1 (Nat.coprime_one_right T) ht hu hh hb hz hs
    (by simpa using hc) hd

end RieselBatch
#print axioms RieselBatch.unit_divisor_bound
#print axioms RieselBatch.pow_two_divisor_bound
