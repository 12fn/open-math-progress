import SevEarly
open Finset OMA.S_oeis_a268298
namespace A268298


lemma sev_sum {p x y z u v w f : ℤ} {k : ℕ} (hp : p ≡ 2 [ZMOD 3])
    (h : x+y+z+u+v+w=f) (hx : (3:ℤ)^k ∣ x) (hz : (3:ℤ)^k ∣ z) (hv : (3:ℤ)^k ∣ v)
    (hy : y*(p^2-1) ≡ -((3:ℤ)^k*p^5) [ZMOD (3:ℤ)^k*3])
    (hu : u*(p^4-1) ≡ -((3:ℤ)^k*p^3) [ZMOD (3:ℤ)^k*3]) :
    (3:ℤ)^k*3 ∣ (f-w)*(p^2-1) := by
  have hd : (3:ℤ) ∣ p^2-1 := Int.modEq_zero_iff_dvd.mp
    (((hp.pow 2).sub_right 1).trans (by decide))
  rw [← h,show x+y+z+u+v+w-w=x+z+v+(y+u) by ring,add_mul]
  exact dvd_add (mul_dvd_mul (dvd_add (dvd_add hx hz) hv) hd)
    (Int.modEq_zero_iff_dvd.mp (sev_three_cancel hp hy hu))

lemma sev_initial {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hl : 2*p^5<3*3^(k+1))
    (he : a (3^k*p^7)=1) :
    (3:ℤ)^(k+1)*3 ∣ (F (p^7) (3^(k+1))-G (3^(k+1)*p) (p^6))*((p:ℤ)^2-1) := by
  have hc := seventh_class hp (by omega) he
  have hc' : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
  have ho := hp.odd_of_ne_two (by omega)
  have hf := fun (i : ℕ) (hi : i<6) => band_early (m:=1) (i:=i) (by omega : 5 ≤ p) ho
    ((show Odd 3 by decide).pow) hl hi
  have h := (inner_endpoint (r:=5) hp (by omega) (by omega) he).2
  change inner p 5 (3^(k+1)) 1 = F (p^7) (3^(k+1)) at h
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,one_mul] at h
  norm_num only [Nat.reduceSub,Nat.reduceAdd,pow_one] at h
  have h4 : p^4 < 3^(k+1) := by have := hp.pos;nlinarith [Nat.mul_le_mul_left (p^4) hp',show 0 < p^4 by positivity]
  have h2 := (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 4)).trans_lt h4
  have hm (i : ℕ) (hi : 0 < i) : 1 < p^i := one_lt_pow₀ hp.one_lt hi.ne'
  apply sev_sum hc' h
  · exact sev_odd hp.pos hp.one_lt hc (by simpa using hf 1 (by decide))
  · exact sev_odd hp.pos (hm 3 (by decide)) ((hc.pow 3).trans (by decide)) (hf 3 (by decide))
  · simpa using sev_odd (m:=2) hp.pos (hm 5 (by decide)) ((hc.pow 5).trans (by decide))
      (k:=k) (by simpa using hf 5 (by decide))
  · simpa only [Nat.cast_pow p] using sev_front hp.pos (hm 2 (by decide)) h2 (m:=5) (hf 2 (by decide))
  · simpa only [Nat.cast_pow p] using sev_front hp.pos (hm 4 (by decide)) h4 (m:=3) (hf 4 (by decide))

