import OddDeeper
open Finset OMA.S_oeis_a268298
namespace A268298

lemma odd_last_low {p t : ℕ} (hp : p.Prime) (ht : p < t) :
    F (p^4) (t*p) ≡ (p:ℤ)^4*(if t ≤ p^3 then 1 else 0) [ZMOD (p:ℤ)^5] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  split
  next h =>
    rw [mul_one,← Nat.cast_pow]
    exact F_deeper (a:=4) (b:=1) hp (by decide) (by decide) dvd_rfl (by simp)
      (by positivity) (by positivity) (by decide)
      (show t*p ≤ p^4 from Nat.mul_le_mul_right p h)
  next h =>
    have h1 := Nat.mul_le_mul_right p (show p^3+1 ≤ t by omega)
    rw [add_mul,one_mul,← pow_succ, show (3:ℕ)+1=4 by decide] at h1
    have hp1 := hp.one_lt
    rw [F,Nat.choose_eq_zero_of_lt (by omega : p^4<t*p-1)]
    simp

lemma odd_last_high {p t : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p < t) :
    F (t*p) (p^4) ≡ (p:ℤ)^4*↑(t/p^3) [ZMOD (p:ℤ)^5] := by
  have h1 := F_deeper_hi (a:=1) (b:=4) hp ho (by decide) (by decide) (by omega : 0 < t)
    (by decide)
  rw [pow_one] at h1
  apply h1.trans
  have h2 := lucas_plus_power hp ho 1 t 3
  rw [one_mul,F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,ho.pow.neg_one_pow,
    pow_one,Nat.choose_one_right] at h2
  rw [pow_succ]
  simpa using h2.neg.mul_left' (c:=(p:ℤ)^4)

def oddCoeff (p t : ℕ) : ℤ :=
  (t:ℤ)+↑(t.choose p)+p*(t+↑(t/p^3)-(if t ≤ p^3 then 1 else 0))

lemma odd_seed {p t : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p < t) :
    inner p 3 t 1 ≡ (p:ℤ)^3*oddCoeff p t [ZMOD (p:ℤ)^5] := by
  have hp0 := hp.pos
  have hp1 := hp.one_lt
  have ht0 : 0 < t := by omega
  have ht1 := Nat.le_mul_of_pos_left (p^4) ht0
  have ht2 := Nat.le_mul_of_pos_left (p^3) ht0
  have hp2 : 1 < p^2 := one_lt_pow₀ hp1 (by decide)
  have hp3 : 1 < p^3 := one_lt_pow₀ hp1 (by decide)
  have hp4 : 1 < p^4 := one_lt_pow₀ hp1 (by decide)
  have h1 := F_first (b:=4) hp (dvd_mul_left (p^4) t) (by positivity) hp1 dvd_rfl
    (Nat.le_self_pow (by decide) _)
  have h2 := F_deeper (a:=3) (b:=2) hp (by decide) (by decide)
    (dvd_mul_left (p^3) t) (dvd_refl (p^2)) (by positivity) (by positivity) (by decide) le_rfl
  have h3 := F_deeper_hi (a:=2) (b:=3) hp ho (by decide) (by decide) ht0 (by decide)
  have h4 := (odd_last_high hp ho ht).sub (odd_last_low hp ht)
  have hh := ((h1.add h2).add h3).add h4
  have htp : 1 < t*p := by nlinarith
  have hpl : p+1 < p^2 := by nlinarith
  have hpl' : p^2+1 < p^3 := by nlinarith
  have hpl'' : p^3+1 < t*p^2 := by nlinarith [Nat.mul_le_mul_right (p^2) ht]
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,one_mul]
  norm_num only [Nat.reduceSub,Nat.reduceAdd,pow_one]
  rw [G_F hp1 (by have := Nat.pow_le_pow_right hp0 (by decide : 2 ≤ 4);omega),
    G_F hp2 (by omega),G_F hp3 hpl'',G,B,if_neg hp4.ne',if_neg htp.ne',sub_zero,add_zero]
  unfold oddCoeff
  convert! hh using 1
  norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.reduceSub,pow_one]
  ring
