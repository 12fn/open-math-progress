import ElevenFinish
open Finset OMA.S_oeis_a268298
namespace A268298

lemma sev_three_cancel {p x y : ℤ} {k : ℕ} (hp : p ≡ 2 [ZMOD 3])
    (ha : x*(p^2-1) ≡ -((3:ℤ)^k*p^5) [ZMOD (3:ℤ)^k*3])
    (hb : y*(p^4-1) ≡ -((3:ℤ)^k*p^3) [ZMOD (3:ℤ)^k*3]) :
    (x+y)*(p^2-1) ≡ 0 [ZMOD (3:ℤ)^k*3] := by
  have h0 : (3:ℤ) ∣ p^5*(p^2+1)+p^3 := by
    rw [← Int.modEq_zero_iff_dvd]
    exact (((hp.pow 5).mul ((hp.pow 2).add_right 1)).add (hp.pow 3)).trans (by decide)
  have h := (ha.mul_right (p^2+1)).add hb
  have h' : (x+y)*(p^2-1)*(p^2+1) ≡ 0 [ZMOD (3:ℤ)^k*3] := by
    convert! h.trans (Int.modEq_zero_iff_dvd.mpr (show (3:ℤ)^k*3 ∣ -((3:ℤ)^k*p^5)*(p^2+1)+ -((3:ℤ)^k*p^3) by
      convert! dvd_neg.mpr (mul_dvd_mul (dvd_refl ((3:ℤ)^k)) h0) using 1;ring)) using 1
    ring
  have hn : ¬(3:ℤ) ∣ p^2+1 := by
    rw [← Int.modEq_zero_iff_dvd]
    exact fun h => (by decide : ¬ ((2:ℤ)^2+1 ≡ 0 [ZMOD 3])) (((hp.pow 2).add_right 1).symm.trans h)
  rw [Int.modEq_zero_iff_dvd,← pow_succ] at h' ⊢
  exact (Nat.prime_iff_prime_int.mp Nat.prime_three).pow_dvd_of_dvd_mul_right _ hn h'
