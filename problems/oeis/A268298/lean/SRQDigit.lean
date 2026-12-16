import SRMore
open Finset OMA.S_oeis_a268298
namespace A268298

theorem variable_plus {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hpq : p < q) (k : ℕ) (ht : t=3^(k+1))
    (htq : t < q) (h : q+1 < t*p) (hu : t*p+1 < 2*q)
    (he : a (3^k*(p*q))=1) :
    (q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p+1)+(p-1)*(t-1) := by
  have ht' : 2 < t := by rw [ht,pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hp1 := hp.one_lt
  have hx := semi_variable (k:=k) hp hq hp3 hq3 hpq
  rw [← ht,he,sub_self,G_swap t (p*q),G_F hp1 (by nlinarith),
    G_F hq.one_lt h,G_F (by omega : 1 < t) (by nlinarith)] at hx
  have h1 := F_residue (e:=p) hq (dvd_mul_left q t) (by positivity) hp1 hpq.le
  have h2 := semi_digit hq (hq.odd_of_ne_two (by omega)) (show Odd 1 by decide) (t*p)
  have h3 := F_residue (e:=t) hq (dvd_mul_left q p) (by positivity) (by omega) (by omega)
  have hd : (t*p+1)/q=1 := Nat.div_eq_of_lt_le (by simpa using (show q ≤ t*p+1 by omega)) (by simpa [two_mul] using hu)
  rw [one_mul,hd,Nat.choose_one_right,Nat.cast_one,one_mul,mul_one,Nat.cast_mul] at h2
  rw [Nat.cast_mul] at h1 h3
  rw [show F (p*q) t = F (t*q) p + F (t*p) q by omega] at h3
  have hh := ((h1.mul_right (((t:ℤ)-1)*(t*p+1))).add
    (h2.mul_right (((t:ℤ)-1)*(p-1)))).sub (h3.mul_right (((p:ℤ)-1)*(t*p+1)))
  apply (mul_dvd_mul_iff_left (by positivity : (q:ℤ) ≠ 0)).mp
  rw [← sq]
  convert! hh.dvd using 1
  ring
