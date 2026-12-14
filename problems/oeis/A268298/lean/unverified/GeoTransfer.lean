import GeoBoth
open Finset OMA.S_oeis_a268298
namespace A268298

lemma geo_transfer {p q W j d r : ℕ} (hp : (p:ℤ)^2 ≡ 1 [ZMOD 3])
    (hq : (q:ℤ)^2 ≡ 1 [ZMOD 3]) (h : (p:ℤ) ≡ q [ZMOD (3:ℤ)^d])
    (hd : 0 < d) (hw : 0 < W) (hW : 3^j ∣ W)
    (hi : ∀ i, 0 < i → i < r → i ∣ W) (hr : 2*r ∣ W) :
    (q:ℤ)^r*geoOddExact p W r ≡ (p:ℤ)^r*geoOddExact q W r [ZMOD (3:ℤ)^(j+d)] := by
  have he : Even W := even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right _ _) hr)
  unfold geoOddExact
  rw [mul_add,mul_add,mul_sum,mul_sum]
  apply Int.ModEq.add
  · apply Int.ModEq.sum
    intro a ha
    have h1 := mem_range.mp ha
    let i := a+1
    have h2 : i < r := by unfold i;omega
    rw [← mul_assoc,← mul_assoc]
    apply geo_weight_lift hp hq h hd hw hW he (hi i (by unfold i;omega) h2)
    have h3 := (three_power_diff hd h.symm
      (show 3^(padicValNat 3 i) ∣ i from pow_padicValNat_dvd)).mul_left
        ((p:ℤ)^(r-i)*(q:ℤ)^(r-i))
    convert! h3 using 1
    · change (q:ℤ)^r*p^(r-i) = _
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel h2.le,mul_comm]
    · change (p:ℤ)^r*q^(r-i) = _
      rw [mul_right_comm,← pow_add,Nat.sub_add_cancel h2.le]
  rw [geoLast,geoLast,← mul_assoc,← mul_assoc]
  apply geo_weight_lift hp hq h hd hw hW he hr
  have h3 : 3^(padicValNat 3 (2*r)) ∣ r :=
    ((by decide : Nat.Coprime 3 2).pow_left _).dvd_of_dvd_mul_left pow_padicValNat_dvd
  have h4 := three_power_diff hd h h3
  rw [Int.modEq_iff_dvd]
  convert! h4.dvd using 1
  ring
#print axioms geo_transfer
