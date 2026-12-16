import RelTotal
open Finset OMA.S_oeis_a268298
namespace A268298

lemma rel_pair_sum {t u v w X Y Z : ℕ} {A B C : ℤ} (ht : 0<t)
    (ha : RelUnit 3 1 (A*u) ((X:ℤ)*(-(t:ℤ))))
    (hb : RelUnit 3 1 (B*v) ((Y:ℤ)*(-(t:ℤ))))
    (hc : RelUnit 3 1 (C*w) ((Z:ℤ)*(-(t:ℤ))))
    (he : A*u+B*v+C*w=0)
    {m : ℕ} (hx : 3^m ∣ X) (hy : 3^m ∣ Y) (hz : 3^m ∣ Z) (k : ℕ) (hk : t=3^k) :
    3^(m+1) ∣ X+Y+Z := by
  have h := ((rel_mod_scale (j:=0) (m:=k) hk ha (a:=m) (by exact_mod_cast hx)).add
    (rel_mod_scale hk hb (a:=m) (by exact_mod_cast hy))).add (rel_mod_scale hk hc (a:=m) (by exact_mod_cast hz))
  rw [he,← add_mul,← add_mul,Int.modEq_iff_dvd,sub_zero,mul_neg,dvd_neg,mul_comm _ (t:ℤ),
    mul_dvd_mul_iff_left (by omega : (t:ℤ) ≠ 0),show 0+1+m=m+1 by omega] at h
  exact_mod_cast h

lemma rel_pair_front {t f g k : ℕ} (hf : 1<f) (hg : 0<g) (hk : t=3^k) (w : ℕ) :
    RelUnit 3 1 (F (t*g) f * ↑((f-1)*w:ℕ))
      (F (g-1) ((f-2)/t+1) * ((g:ℤ)*w) * (-(t:ℤ))) := by
  have h := (rel_front Nat.prime_three hg (by simp : 3^0 ∣ g) hf k).scale (w:ℤ)
  rw [← hk,mul_comm g t,Nat.cast_mul] at h
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤f),Nat.cast_one,← mul_assoc]
  convert! h using 1
  ring

lemma rel_pair_rear {t M k : ℕ} (hk : t=3^k) (w : ℕ) :
    RelUnit 3 1 (-F M t * ↑((M+1)*w:ℕ))
      (↑(((M+1)/t)*w:ℕ) * (-(t:ℤ))) := by
  have h := (rel_rear Nat.prime_three (by decide) (by decide : 0<1) (by simp : 3^0 ∣ 1) M k).scale (-(w:ℤ))
  rw [← hk,one_mul,show F ((M+1)/t) (1+1) = -↑((M+1)/t:ℕ) by simp [F]] at h
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  convert! h using 1 <;> ring
