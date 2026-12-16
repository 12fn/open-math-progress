import PQSeed
open Finset OMA.S_oeis_a268298
namespace A268298

lemma G_next_sq {p u v : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v) (hvp : v < p^2) :
    G (u*p^3) (v*p) ≡ ↑(u*p^3) [ZMOD (p:ℤ)^4] := by
  have h0 := hp.pos
  have h1 := hp.one_lt
  have hv' : 1 < v*p := by nlinarith
  have hv2 : v*p+1 < p^3 := by nlinarith [Nat.mul_le_mul_right p hvp]
  have hp2 : p^2 < p^3 := by exact pow_lt_pow_right₀ hp.one_lt (by decide)
  have hu' := Nat.le_mul_of_pos_left (p^3) hu
  rw [G,B,if_neg hv'.ne',if_neg (by omega : u*p^3 ≠ 1),
    show F (v*p) (u*p^3) = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : v*p < u*p^3-1)],
    sub_zero,sub_zero,add_zero]
  exact F_first hp (dvd_mul_left (p^3) u) (by positivity) hv' (dvd_mul_left _ _) (by omega)

lemma inner_four_sq {p u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) (hv : 0 < v)
    (hup : u < p^2) (hvp : v < p^2) :
    inner p 2 u v ≡ (p:ℤ)^2*((D u v - D v u)+p*((u:ℤ)-v)) [ZMOD (p:ℤ)^4] := by
  have h := ((G_next_sq hp hu hv hvp).add (G_twodigit hp ho hu hv (by decide : 2 ≤ 2))).sub
    (G_next_sq hp hv hu hup)
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,show 2-1=1 by decide,
    Nat.sub_self,Nat.sub_zero,pow_one]
  rw [G_swap (u*p) (v*p^3),← sub_eq_add_neg]
  convert! h using 1
  push_cast
  ring


lemma pq_fourth_mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q<p) (h : 3*p<q^2) (hd : (q:ℤ)^4 ∣ interior q 2 3 p) :
    (q:ℤ)^2 ∣ (↑p+1)*(4*↑q-↑p*(↑p-4)) := by
  have ho := hq.odd_of_ne_two (by omega)
  have hp0 := hp.pos
  have h0 : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h1 := inner_four_sq hq ho (by omega : 0<3*p) (by decide : 0<1) h (by omega)
  have h2 := inner_four_sq hq ho (by decide : 0<3) hp0 (by omega) (by omega)
  have h3 : interior q 2 3 p ≡ (q:ℤ)^2*(central 3 p+q*(2*(p:ℤ)+2)) [ZMOD (q:ℤ)^4] := by
    rw [inner_prime_sum hp,central,prime_anti hp (fun f g => D (3*g) f - D f (3*g)),mul_one]
    convert! h1.add h2 using 1
    push_cast
    ring
  have h4 := Int.modEq_zero_iff_dvd.mp (h3.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
  rw [show 4=2+2 by decide,pow_add,mul_dvd_mul_iff_left (pow_ne_zero 2 h0)] at h4
  have h5 := dvd_mul_of_dvd_right h4 2
  rw [mul_add,central_prime hp (by omega)] at h5
  convert! h5 using 1
  ring

lemma pq_second_mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (h : (q:ℤ)^2 ∣ interior q 0 3 p) : q ∣ p-4 ∨ q ∣ p+1 := by
  have h0 : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hh := Int.modEq_zero_iff_dvd.mp ((interior_zero hq (by decide : 0<3) p).symm.trans
    (Int.modEq_zero_iff_dvd.mpr h))
  rw [sq,mul_dvd_mul_iff_left h0] at hh
  have ht := dvd_mul_of_dvd_right hh 2
  rw [central_prime hp (by omega),neg_mul,neg_mul,dvd_neg,← Nat.cast_ofNat (R:=ℤ) (n:=4),
    ← Nat.cast_sub (by omega : 4 ≤ p)] at ht
  have hd : q ∣ p*(p-4)*(p+1) := by exact_mod_cast ht
  rw [hq.dvd_mul,hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq hp] at hd
  exact hd.imp_left (fun h => h.resolve_left hqp.ne)
