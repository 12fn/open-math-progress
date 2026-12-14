import OddGeoCalc
open Finset OMA.S_oeis_a268298
namespace A268298

def geoLast (p W r : ℕ) : ℤ := ((p:ℤ)^r-1)*geoWeight p W (2*r)

def geoOddExact (p W r : ℕ) : ℤ :=
  (∑ j ∈ range (r-1), (p:ℤ)^(r-(j+1))*geoWeight p W (j+1)) + geoLast p W r

lemma odd_geo_nonzero {p W r m : ℕ} (hc : p ≡ 2 [MOD 3]) (hm : m ∣ 243)
    (ht : ∀ x : Fin 243, x.val%3=2 → geoOddValue (x.val+243) W r % m ≠ 0) :
    ¬geoOddExact p W r ≡ 0 [ZMOD (m:ℤ)] := by
  intro he
  have hh : p%3=2 := hc
  have h : ¬3 ∣ p := by omega
  let x := p%243+243
  have hx : x ≡ p [MOD 243] := by dsimp [x,Nat.ModEq];omega
  have hx' : 0 < x := by dsimp [x];omega
  have hxm : (x:ℤ) ≡ p [ZMOD 243] := by exact_mod_cast hx
  have hv : (↑(geoOddValue x W r):ℤ) ≡ geoOddExact p W r [ZMOD 243] := by
    rw [geoOddValue,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ hx'),
      Nat.cast_pow,Nat.cast_one,geoOddExact,geoLast]
    exact (geoTable_mod h hx W r _).add
      (((hxm.pow r).sub_right 1).mul (geoWeight_mod h hx _ _))
  have hz := (hv.of_dvd (by exact_mod_cast hm : (m:ℤ) ∣ 243)).trans he
  have hz' : geoOddValue x W r ≡ 0 [MOD m] := by exact_mod_cast hz
  exact ht ⟨p%243,by omega⟩ (by dsimp;omega) (by simpa using (show _ % m = _ % m from hz'))

lemma geoLast_eq {p W r : ℕ} (h : 2*r ∣ W) :
    ((p:ℤ)^r+1)*geoLast p W r = (p:ℤ)^W-1 := by
  rw [geoLast,← geoWeight_eq h p,show (p:ℤ)^(2*r)=((p:ℤ)^r)^2 by rw [mul_comm 2,pow_mul]]
  ring

lemma geoLast_nine {p W r : ℕ} (h : ¬3 ∣ p) (hd : 9 ∣ W/(2*r)) : (9:ℤ) ∣ geoLast p W r := by
  have h1 : p^2 ≡ 1 [MOD 3] := by
    rcases (by omega : p%3=1 ∨ p%3=2) with h'|h'
    · exact ((show p ≡ 1 [MOD 3] from h').pow 2).trans (by decide)
    exact ((show p ≡ 2 [MOD 3] from h').pow 2).trans (by decide)
  have hx : (p:ℤ)^(2*r) ≡ 1 [ZMOD 3] := by
    rw [pow_mul]
    have h' : (p:ℤ)^2 ≡ 1 [ZMOD 3] := by exact_mod_cast h1
    simpa using h'.pow r
  have hg := geom_tower (x:=(p:ℤ)^(2*r)) (a:=1) (b:=2)
    (by decide) (by rw [pow_one];exact hx.symm.dvd) hd
  exact dvd_mul_of_dvd_right ((hg.of_dvd (by decide : (9:ℤ) ∣ 3^(1+2))).dvd_iff.mpr
    (by exact_mod_cast hd)) _

lemma geo_end_three {M t b : ℕ} (ht : t=3^(b+3)) (hm : t ≤ M+1) (hh : 27*(M+1-t) ≤ t) :
    F M t * ((M:ℤ)+1) ≡ (t:ℤ) [ZMOD (t:ℤ)*27] := by
  let e := M+1-t
  have ho : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have he : t+e=M+1 := Nat.add_sub_of_le hm
  have he' : e ≤ 3^b := by
    rw [ht,pow_add] at hh
    unfold e;rw [ht,pow_add];omega
  have h1 := choose_shift_pow (x:=t) (n:=e) (a:=3) Nat.prime_three
    (by rw [ht,add_comm 3]) he' (by decide)
  rw [Nat.choose_self,Nat.cast_one,← Nat.choose_symm_add] at h1
  rw [he] at h1
  have h2 := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ho.pos] at h2
  rw [F_odd _ ho,mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h2,Nat.cast_mul,mul_comm _ (t:ℤ)]
  simpa using h1.mul_left' (c:=(t:ℤ))

lemma geo_odd_end {p W r t b : ℕ} (ht : t=3^(b+3)) (hm : t ≤ p^r+1)
    (hh : 27*(p^r+1-t) ≤ t) (hp : ¬3 ∣ p) (hw : 2*r ∣ W) (hd : 9 ∣ W/(2*r)) :
    F (p^r) t*((p:ℤ)^W-1) ≡ (t:ℤ)*geoLast p W r [ZMOD (t:ℤ)*243] := by
  have he := geo_end_three ht hm hh
  rw [Nat.cast_pow p] at he
  obtain ⟨w,hw'⟩ := geoLast_nine hp hd
  obtain ⟨v,hv⟩ := he.dvd
  rw [Int.modEq_iff_dvd,← geoLast_eq (p:=p) hw,hw']
  exact ⟨v*w,by linear_combination 9*w*hv⟩
#print axioms geo_odd_end
