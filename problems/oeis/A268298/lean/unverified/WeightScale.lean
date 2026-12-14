import TripleGeom
open Finset OMA.S_oeis_a268298
namespace A268298

lemma scaled_good {t g y n : ℕ} (hy : 1 < y) (hu : y+1 < t*g)
    (hz : F (t*g-1) (y-1) ≡ 1 [ZMOD 9])
    (hx : (y:ℤ) ≡ 1 [ZMOD 3]) (hn : (y:ℤ) ≡ 1 [ZMOD 9] ∨ 3 ∣ n) :
    ((y:ℤ)^n-1)*G (t*g) y ≡ -(t:ℤ)*g*y*n [ZMOD 9*t] := by
  have hh : G (t*g) y*((y:ℤ)-1) = -((t:ℤ)*g*F (t*g-1) (y-1)) := by
    simpa only [F,show y-1-1=y-2 by omega,Nat.cast_mul] using (front_shift hy hu)
  rw [← geom_sum_mul,mul_assoc,mul_comm _ (G _ _),hh]
  have he := ((geom_weight hx hn).mul hz).mul_left (-(g:ℤ))
  rw [mul_one] at he
  obtain ⟨z,hz'⟩ := he.dvd
  rw [Int.modEq_iff_dvd]
  refine ⟨z,?_⟩
  linear_combination (t:ℤ)*hz'

lemma period_weight {p k u l r n : ℕ} (hp : 1 < p) (ho : Odd p) (hu : 0 < u)
    (hd : 3 ∣ p^u-1) (hl : 0 < l) (hr : u*l ≤ r) (hn : l*n=840)
    (ht : p^(u*l) < 3^(k+1)) (hz : p^(u*l) ≤ 3^k ∨ 2*3^k+1 < p^(u*l)) :
    ((p:ℤ)^(u*840)-1)*G (3^(k+1)*p^(r-u*l)) (p^(u*l)) ≡
      -(↑(3^(k+1) : ℕ):ℤ)*p^r*n [ZMOD 9*↑(3^(k+1):ℕ)] := by
  have hp0 : 0 < p := by omega
  have hx := one_lt_pow₀ hp (show u*l ≠ 0 by positivity)
  have hh : p^(u*l)+1<3^(k+1)*p^(r-u*l) :=
    (odd_step ho.pow ((by decide : Odd 3).pow) ht).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have hc : (p:ℤ)^u ≡ 1 [ZMOD 3] := by
    have hv := one_lt_pow₀ hp hu.ne'
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,← Nat.cast_pow,← Nat.cast_one (R:=ℤ),
      ← Nat.cast_sub (by omega : 1 ≤ p^u)]
    exact_mod_cast hd
  have h3 : (↑(p^(u*l)) : ℤ) ≡ 1 [ZMOD 3] := by
    rw [Nat.cast_pow,pow_mul];simpa using hc.pow l
  have h9 : (↑(p^(u*l)) : ℤ) ≡ 1 [ZMOD 9] ∨ 3 ∣ n := by
    rcases Nat.prime_three.dvd_mul.mp (show 3 ∣ l*n by rw [hn];decide) with ⟨z,hz'⟩|h
    · left
      rw [Nat.cast_pow,pow_mul,hz',pow_mul]
      simpa using (cube_mod_nine hc).1.pow z
    exact .inr h
  have hs := scaled_good hx hh (shift_good (by positivity) hx ht.le hz) h3 h9
  rw [Nat.cast_pow p (u*l),← pow_mul,mul_assoc u,hn,Nat.cast_pow p,
    mul_assoc _ ((p:ℤ)^(r-u*l)),← pow_add,Nat.sub_add_cancel hr] at hs
  exact hs
