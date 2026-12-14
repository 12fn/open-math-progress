import ElevenJoin
open Finset OMA.S_oeis_a268298
namespace A268298

theorem eleven_times_prime {q k : ℕ} (hq : q.Prime) (h11 : 11<q)
    (hl : 3^(k+1)<q) : a (3^k*(11*q))≠1 := by
  intro he
  have hp : Nat.Prime 11 := by decide
  by_cases hk : k=0
  · exact semiprime hp hq (by decide) (by omega) h11 (by simpa [hk] using he)
  let t := 3^(k+1)
  change t<q at hl
  have hq3 : ¬3 ∣ q := fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h;omega)
  have h3 : ¬3 ∣ 11*q := fun h => (Nat.prime_three.dvd_or_dvd h).elim (by decide) hq3
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have h9 : 9 ≤ t := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤k+1)
  have ho := hq.odd_of_ne_two (by omega)
  have ht' : Odd t := (by decide : Odd 3).pow
  have hb : q<11*t ∨ t<11 := by
    by_cases h : q<11*t
    · exact .inl h
    have hh : 11*t ≠ q := fun h' => hq3 (by rw [← h'];exact dvd_mul_of_dvd_right ht3 _)
    have hh' : 3^(k+1)*11<q := by change t*11<q;omega
    have := larger_minFac hq (by decide : 1<11) (by decide) (by decide) hh' he
    rw [hp.minFac_eq] at this
    exact .inr this
  have hb' : 2*q<3*(t*11) := lt_of_not_ge fun h =>
    large_odd_prime hq ((by decide : Odd 11).mul ho) h3 (by omega) h he
  have ht := elevenCheck_large hq h11 (rfl : t=3^(k+1)) (by omega) (by omega) hl he
  have h27 : 27 ∣ t := pow_dvd_pow 3 (show 3≤k+1 by
    by_contra! h
    have : t ≤ 3^2 := Nat.pow_le_pow_right (by decide : 0<3) (by omega)
    omega)
  have hu : q<11*t := by omega
  have hs := semi_variable (k:=k) hp hq (by decide) (by omega) h11
  change a (3^k*(11*q))-1 = G (t*q) 11+G (t*11) q+G t (11*q) at hs
  rw [he,sub_self,G_F (by decide : 1<11) (by nlinarith),
    G_F hq.one_lt (odd_step ho (ht'.mul (by decide)) (by omega)),G_swap t,
    G_F (by omega : 1<t) (by omega),F_odd _ (by decide : Odd 11),F_odd _ ho,F_odd _ ht',
    mul_comm t 11] at hs
  have hA : elevenA t q = elevenA q t + (t*q).choose 10 := by
    change ((0:ℤ) = ↑((t*q).choose 10)+↑(elevenA q t)+ -↑(elevenA t q)) at hs
    omega
  have hE := eleven_error ht hl.le hu
  have h96 : 96*t<11*q := by
    by_contra! h
    by_cases hh : q≤2*t
    · have := eleven_early ht hl hh;omega
    have := eleven_mid ht h27 (by omega : 2*t<q) h
    unfold elevenA at *;omega
  have h44 : 5*q<44*t := by
    by_contra! h
    have := eleven_high ht h27 h hu
    unfold elevenA at *;omega
  have hj : (11*q+1)/t=96 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hd := rel_middle hp hq (by decide) (rfl : t=3^(k+1)) (by omega) hl (by omega) (by omega) he
  rw [hj] at hd
  exact eleven_fail hq3 hd
#print axioms eleven_times_prime
