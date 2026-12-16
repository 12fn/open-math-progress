import SemiVariable
open Finset OMA.S_oeis_a268298
namespace A268298

lemma semi_digit {p u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : Odd u) (n : ℕ) :
    F n (u*p)*((n:ℤ)+1) ≡ (p:ℤ)*(u*↑(((n+1)/p).choose u)) [ZMOD (p:ℤ)^2] := by
  have hl := lucas_plus_one hp ho u (n+1)
  conv_rhs at hl => rw [F,Nat.add_sub_cancel,hu.neg_one_pow,neg_one_mul]
  have h := (hl.mul_left (-(u:ℤ))).mul_left' (c:=(p:ℤ))
  rw [sq,← Nat.cast_one (R:=ℤ),← Nat.cast_add,F_mul_upper (Nat.mul_pos hu.pos hp.pos),Nat.cast_mul]
  convert! h using 1 <;> ring

theorem variable_digit {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hpq : p < q) (k : ℕ) (ht : t=3^(k+1))
    (htp : t < p) (h : t*p+1 < q) (he : a (3^k*(p*q))=1) :
    let J := (t*q+1)/p
    let K := (q+1)/p
    (p:ℤ) ∣ ((t:ℤ)-1)*J*(q+1)-(t-1)*t*↑(K.choose t)*(t*q+1)+q*(t*q+1)*(q+1) := by
  have ht' : 2 < t := by rw [ht,pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hp1 := hp.one_lt
  have htp' := Nat.le_mul_of_pos_right t hp0
  have hx := semi_variable (k:=k) hp hq hp3 hq3 hpq
  rw [← ht,he,sub_self,G_swap (t*p) q,G_swap t (p*q),G_F hp1 (by nlinarith),
    G_F (by omega : 1 < t*p) h,G_F (by omega : 1 < t) (by nlinarith)] at hx
  have ho := hp.odd_of_ne_two (by omega)
  have h1 := semi_digit hp ho (by decide : Odd 1) (t*q)
  rw [one_mul,Nat.choose_one_right,Nat.cast_one,one_mul,Nat.cast_mul,
    show F (t*q) p=F q (t*p)+F (p*q) t by omega] at h1
  have h2 := semi_digit hp ho (show Odd t by rw [ht];exact (by decide : Odd 3).pow) q
  have h3 := F_residue (e:=t) hp (dvd_mul_right p q) (by positivity) (by omega) htp.le
  rw [Nat.cast_mul] at h3
  have hh := ((h1.mul_right (((t:ℤ)-1)*(q+1))).sub
    (h2.mul_right (((t:ℤ)-1)*(t*q+1)))).sub (h3.mul_right (((t:ℤ)*q+1)*(q+1)))
  dsimp only
  apply (mul_dvd_mul_iff_left (by positivity : (p:ℤ) ≠ 0)).mp
  rw [← sq]
  convert! hh.dvd using 1
  ring
#print axioms variable_digit
