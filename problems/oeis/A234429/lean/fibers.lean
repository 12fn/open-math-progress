import OMAStatements.S_oeis_a234429

namespace A234429

lemma same_quotient (a b N : ℕ) (hN : 0<N) (h : a/N=b/N) : b-a<N := by
  have ha := Nat.mod_add_div a N
  have hb := Nat.mod_add_div b N
  have hmod := Nat.mod_lt b hN
  rw [h] at ha
  omega

lemma high_block_inj_le (p q N : ℕ) (hp : N≤1000*p) (hN : 0<N)
    (hpq : p≤q) (hr : p%1000=q%1000) (hb : p^2/N=q^2/N) : p=q := by
  have hd := same_quotient (p^2) (q^2) N hN hb
  by_contra hne
  have hgap : p+1000 ≤ q := by omega
  have hsq := Nat.mul_self_le_mul_self hgap
  have hpow := Nat.pow_le_pow_left hpq 2
  have : q^2 < p^2+N := by omega
  nlinarith

lemma low_block_inj_le (p q k : ℕ) (hpq : p≤q) (hp : p.Coprime 10)
    (hr : p%20=q%20) (hh : (2*p)/10^k=(2*q)/10^k) (hb : p^2%10^k=q^2%10^k) :
    p=q := by
  let v := (p+q)/2
  have hv : v ≡ p [MOD 10] := by change ((p+q)/2)%10=p%10; omega
  have hvc : v.Coprime 10 := hv.gcd_eq.trans hp
  have hsum : 2*v=p+q := by dsimp [v]; omega
  have hsq : (10^k) ∣ q^2-p^2 :=
    (show p^2 ≡ q^2 [MOD 10^k] from hb).dvd'
  have hfact : q^2-p^2 = (2*(q-p))*v := by
    have hpow : p^2≤q^2 := Nat.pow_le_pow_left hpq 2
    zify [hpow,hpq]
    have he : 2*(v:ℤ)=(p:ℤ)+q := by exact_mod_cast hsum
    linear_combination ((p:ℤ)-q)*he
  rw [hfact] at hsq
  have hd : 10^k ∣ 2*(q-p) := (hvc.symm.pow_left k).dvd_of_dvd_mul_right hsq
  have hlt := same_quotient (2*p) (2*q) (10^k) (by positivity) hh
  by_contra hne
  have hdle := Nat.le_of_dvd (show 0<2*(q-p) by omega) hd
  omega

end A234429
