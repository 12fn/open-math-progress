import SevStart
open Finset OMA.S_oeis_a268298
namespace A268298


lemma sev_front {p k m e : ℕ} (hp : 0 < p) (he : 1 < e)
    (ht : e < 3^(k+1)) (hf : e+1<3^(k+1)*p^m) :
    G (3^(k+1)*p^m) e * ((e:ℤ)-1) ≡ -((3:ℤ)^(k+1)*p^m) [ZMOD (3:ℤ)^(k+1)*3] := by
  rw [front_shift he hf]
  have h := alt_choose (d:=3^(k+1)*p^m-1) (b:=k+1) (i:=e-2) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by positivity : 0 < 3^(k+1)*p^m)];exact dvd_mul_right _ _) (by omega)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,mul_one] using
    ((h.mul_left ((p:ℤ)^m)).mul_left' (c:=(3:ℤ)^(k+1))).neg

lemma sev_odd {p k m e : ℕ} (hp : 0 < p) (he : 1 < e)
    (hc : e ≡ 2 [MOD 3]) (hf : e+1<3^(k+1)*p^m) :
    (3:ℤ)^(k+1) ∣ G (3^(k+1)*p^m) e := by
  rw [G_F he hf]
  change e % 3 = 2 at hc
  have hn : ¬3 ∣ e-1 := by intro h;obtain ⟨u,hu⟩ := h;omega
  exact Int.modEq_zero_iff_dvd.mp (F_mod Nat.prime_three (dvd_mul_right _ _) (by positivity) he hn)

