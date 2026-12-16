import Scratch

namespace FourPositiveCubes

theorem no_equal_pair_sums {p w x y z : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hw : 0 < w) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : p^3=w^3+x^3+y^3+z^3) : w+x ≠ y+z := by
  intro heq
  have hw3 : 0 < w^3 := pow_pos hw _
  have hx3 : 0 < x^3 := pow_pos hx _
  have hy3 : 0 < y^3 := pow_pos hy _
  have hz3 : 0 < z^3 := pow_pos hz _
  have hwp : w < p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hxp : x < p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hsdiv : w+x ∣ p^3 := by
    apply Int.natCast_dvd_natCast.mp
    have hc' : (p : ℤ)^3=(w : ℤ)^3+(x : ℤ)^3+(y : ℤ)^3+(z : ℤ)^3 := by
      exact_mod_cast hc
    have heq' : (w : ℤ)+x=(y : ℤ)+z := by exact_mod_cast heq
    refine ⟨(w : ℤ)^2-w*x+x^2+y^2-y*z+z^2, ?_⟩
    push_cast
    calc
      (p : ℤ)^3 = w^3+x^3+y^3+z^3 := hc'
      _ = ((w : ℤ)+x)*(w^2-w*x+x^2)+((y : ℤ)+z)*(y^2-y*z+z^2) := by ring
      _ = _ := by rw [← heq']; ring
  obtain ⟨e, he, hs⟩ := (Nat.dvd_prime_pow hp).mp hsdiv
  have hsum : w+x=p := by
    interval_cases e
    · norm_num at hs
      omega
    · simpa using hs
    · nlinarith
    · nlinarith [sq_nonneg (p-2 : ℤ)]
  have hsum' : y+z=p := by omega
  have he1 : w^3+x^3+3*w*x*p=p^3 := by rw [← hsum]; ring
  have he2 : y^3+z^3+3*y*z*p=p^3 := by rw [← hsum']; ring
  have he : p*p^2=p*(3*(w*x+y*z)) := by nlinarith [he1,he2,hc]
  have hs : p^2=3*(w*x+y*z) := Nat.eq_of_mul_eq_mul_left hp.pos he
  have hd : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p^2 from ⟨_,hs⟩)
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

end FourPositiveCubes
