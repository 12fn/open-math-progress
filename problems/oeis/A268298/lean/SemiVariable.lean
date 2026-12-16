import FortyFinish
open Finset OMA.S_oeis_a268298
namespace A268298

lemma semi_variable {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3)
    (hq3 : q ≠ 3) (h : p < q) :
    a (3^k*(p*q)) - 1 = G (3^(k+1)*q) p + G (3^(k+1)*p) q + G (3^(k+1)) (p*q) := by
  let t := 3^(k+1)
  have ht : 2 < t := by unfold t;rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hp0 := hp.pos
  have hq0 := hq.pos
  have h1 := hp.one_lt
  have h2 : ¬3 ∣ p*q := by
    intro hd
    rcases Nat.prime_three.dvd_or_dvd hd with h'|h'
    · exact hp3 ((hp.eq_one_or_self_of_dvd 3 h').resolve_left (by decide)).symm
    · exact hq3 ((hq.eq_one_or_self_of_dvd 3 h').resolve_left (by decide)).symm
  have hc := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp0 h)).symm
  have he := residual (k := k) (by positivity : 0 < p*q) h2
  rw [← pow_one q,
    sum_prime_factor hq hc 1 (fun f g => G (3^(k+1)*g) f),pow_one] at he
  simp only [sum_range_succ,sum_range_zero,zero_add, tsub_zero, pow_one, tsub_self, pow_zero,
    mul_one] at he
  rw [Nat.sum_divisorsAntidiagonal (fun f g => G (3^(k+1)*(g*q)) f + G (3^(k+1)*g) (f*q)),
      hp.divisors,sum_insert (by simp [hp.ne_one.symm]), sum_singleton,
      Nat.div_self hp0,Nat.div_one,one_mul,mul_one,G_unit (show 2 < 3^(k+1)*(p*q) by exact ht.trans_le (Nat.le_mul_of_pos_right _ (by positivity)))] at he
  rw [he]
  ring
theorem variable_cubic {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hpq : p < q) (k : ℕ) (ht : t=3^(k+1))
    (h : t*p+1 < q) (he : a (3^k*(p*q))=1) :
    (q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p-1)+(p-1)*(t-1) := by
  have ht' : 2 < t := by rw [ht,pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hp1 := hp.one_lt
  have htp := Nat.le_mul_of_pos_right t hp0
  have hx := semi_variable (k:=k) hp hq hp3 hq3 hpq
  rw [← ht,he,sub_self,G_swap (t*p) q,G_swap t (p*q),G_F hp1 (by nlinarith),
    G_F (by omega : 1 < t*p) h,G_F (by omega : 1 < t) (by nlinarith)] at hx
  have h1 := F_residue (e:=p) hq (dvd_mul_left q t) (by positivity) hp1 hpq.le
  have h2 := F_residue (e:=t*p) hq (dvd_refl q) hq0 (by omega) (by omega)
  have h3 := F_residue (e:=t) hq (dvd_mul_left q p) (by positivity) (by omega) (by omega)
  rw [show F (t*q) p=F q (t*p)+F (p*q) t by omega,Nat.cast_mul] at h1
  rw [Nat.cast_mul] at h2 h3
  have hh := ((h1.mul_right (((t:ℤ)-1)*(t*p-1))).sub
    (h2.mul_right (((t:ℤ)-1)*(p-1)))).sub (h3.mul_right (((p:ℤ)-1)*(t*p-1)))
  apply (mul_dvd_mul_iff_left (by positivity : (q:ℤ) ≠ 0)).mp
  rw [← sq]
  convert! hh.dvd using 1
  ring
#print axioms variable_cubic
