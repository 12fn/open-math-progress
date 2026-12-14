import SevUpper
open Finset OMA.S_oeis_a268298
namespace A268298


lemma sev_lower {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (ht : 3^(k+1) < p^5) (hc : p ≡ 2 [MOD 3]) :
    2*G (3^(k+1)*p) (p^6)*((p:ℤ)^6-1) ≡ -((3:ℤ)^(k+1)*2*0) [ZMOD (3:ℤ)^(k+1)*9] := by
  have hp0 := hp.pos
  have hto : Odd (3^(k+1)) := (by decide : Odd 3).pow
  have h6 : 3^(k+1)*p+1<p^6 := by
    simpa using band_late (b:=5) (m:=1) (i:=6) (by omega : 5 ≤ p) (hp.odd_of_ne_two (by omega))
      hto (show 2*3^(k+1)<3*p^5 by omega) (by decide) (by decide) (.inr ht)
  have he : 1 < 3^(k+1)*p := by nlinarith [Nat.le_mul_of_pos_left p (by positivity : 0 < 3^(k+1))]
  have hn : ¬3^1 ∣ p^6+1 := by
    have h : p^6+1 ≡ 2 [MOD 3] := ((hc.pow 6).add_right 1).trans (by decide)
    rw [pow_one,← Nat.modEq_zero_iff_dvd]
    exact fun hh => (by decide : ¬2 ≡ 0 [MOD 3]) (h.symm.trans hh)
  have hd := choose_back (m:=k) (x:=3^(k+1)*p) Nat.prime_three
    (by rw [add_comm 1];exact dvd_mul_right _ _) (by positivity) hn
  have h9 : (9:ℤ) ∣ (p:ℤ)^6-1 := by
    have hc' : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
    have hk : (3:ℤ) ∣ (p:ℤ)^4+p^2+1 := Int.modEq_zero_iff_dvd.mp
      (((sev_K hc').of_dvd (by decide : (3:ℤ) ∣ 9)).trans (by decide))
    have h2 : (3:ℤ) ∣ (p:ℤ)^2-1 := Int.modEq_zero_iff_dvd.mp
      (((hc'.pow 2).sub_right 1).trans (by decide))
    convert! mul_dvd_mul h2 hk using 1;ring
  rw [mul_zero,neg_zero,Int.modEq_zero_iff_dvd,G_swap,G_F he h6]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (dvd_neg.mpr hd) _) h9

