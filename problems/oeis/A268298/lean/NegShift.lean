import NegBase
open Finset OMA.S_oeis_a268298
namespace A268298


lemma choose_neg_drop {n d k j b : ℕ} (hd : 0 < d) (hk : Even k)
    (hj : 0 < j) (hb : k < 2^(b+1)) (h : 2^(j+b) ∣ n+d) :
    (n.choose k:ℤ) ≡ ↑((d+k-1).choose k) [ZMOD (2:ℤ)^j] := by
  rw [choose_neg_shift n d,choose_negative hd hk,Int.modEq_iff_dvd,
    sub_add_cancel_left,dvd_neg]
  apply dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_left
  exact choose_low_vanish h (by omega) (Nat.not_dvd_of_pos_of_lt
    (by omega) (by have := mem_range.mp hi;omega)) hj

lemma choose_mid_two {n b c : ℕ} (hn : n=2^(b+1)*c) (hn0 : 0 < n) :
    (n.choose (2^b):ℤ) ≡ 2*c [ZMOD 4] := by
  have hx : 0 < 2^b := by positivity
  have hh := Nat.add_one_mul_choose_eq (n-1) (2^b-1)
  rw [Nat.sub_add_cancel hn0,Nat.sub_add_cancel hx] at hh
  have he : n.choose (2^b)=2*c*(n-1).choose (2^b-1) := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [← hh]
    rw [hn,pow_succ]
    ring
  have hz := alt_choose Nat.prime_two (d:=n-1) (i:=2^b-1) (b:=b)
    (by rw [Nat.sub_add_cancel hn0,hn,pow_succ];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by omega)
  have h1 := (show (-1:ℤ) ≡ 1 [ZMOD 2] by decide).pow (2^b-1)
  rw [one_pow] at h1
  have hm := (h1.symm.mul_right (↑((n-1).choose (2^b-1)):ℤ)).trans hz
  rw [one_mul] at hm
  rw [he,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  simpa only [mul_one,show (2:ℤ)*2=4 by decide,Nat.cast_ofNat] using
    (hm.mul_left (c:ℤ)).mul_left' (c:=(2:ℤ))

lemma two_choose_scale (u v r : ℕ) :
    (v.choose (u*2^r):ℤ) ≡ ↑((v/2^r).choose u) [ZMOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div (n:=v) (k:=u*2^r*2) (p:=2)
    rw [Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide : 0 < 2),Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.cast_ofNat] at h
    refine h.trans ?_
    simpa only [Nat.div_div_eq_div_mul,mul_comm 2 (2^r)] using ih (v/2)

