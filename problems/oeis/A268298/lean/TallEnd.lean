import TallGeom
open Finset OMA.S_oeis_a268298
namespace A268298

lemma geo_end_precise {M t b j : ℕ} (hj : 0 < j) (ht : t=3^(b+j)) (hm : t ≤ M+1) (hh : 3^j*(M+1-t) ≤ t) :
    F M t * ((M:ℤ)+1) ≡ (t:ℤ) [ZMOD (t:ℤ)*3^j] := by
  let e := M+1-t
  have ho : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have he : t+e=M+1 := Nat.add_sub_of_le hm
  have he' : e ≤ 3^b := by
    rw [ht,pow_add,mul_comm (3^b)] at hh
    unfold e;rw [ht,pow_add,mul_comm (3^b)]
    exact (Nat.mul_le_mul_left_iff (by positivity : 0 < 3^j)).mp hh
  have h1 := choose_shift_pow (x:=t) (n:=e) (a:=j) Nat.prime_three
    (by rw [ht,add_comm j]) he' hj
  rw [Nat.choose_self,Nat.cast_one,← Nat.choose_symm_add] at h1
  rw [he] at h1
  have h2 := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ho.pos] at h2
  rw [F_odd _ ho,mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h2,Nat.cast_mul,mul_comm _ (t:ℤ)]
  simpa using h1.mul_left' (c:=(t:ℤ))

lemma tall_rear {p j W n t b : ℕ} (hp : p ≡ 2 [MOD 3]) (hn : Odd n) (hW : 0 < W)
    (hw : 3^j ∣ W) (hd : n ∣ W) (hw' : 3 ∣ W/n) (hj : 0 < j) (ht : t=3^(b+j))
    (hm : t ≤ p^n+1) (hh : 3^j*(p^n+1-t) ≤ t) :
    F (p^n) t*((p:ℤ)^(2*W)-1) ≡
      (t:ℤ)*((p:ℤ)^n*(2*↑(W/n : ℕ))) [ZMOD (t:ℤ)*3^(j+1)] := by
  have h1 := geo_end_precise hj ht hm hh
  rw [Nat.cast_pow p] at h1
  have h2 := tall_last hp hn hW hw hd
  have hv : (3:ℤ) ∣ geoLast p (2*W) n :=
    (h2.of_dvd (dvd_pow_self _ (by omega : j+1 ≠ 0))).dvd_iff.mpr
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by exact_mod_cast hw') _) _)
  apply Int.ModEq.trans _ (h2.mul_left' (c:=(t:ℤ)))
  rw [← geoLast_eq (p:=p) (mul_dvd_mul_left 2 hd),Int.modEq_iff_dvd]
  obtain ⟨v,hv⟩ := hv
  obtain ⟨u,hu⟩ := h1.dvd
  rw [hv,pow_succ]
  exact ⟨u*v,by linear_combination 3*v*hu⟩
#print axioms tall_rear
