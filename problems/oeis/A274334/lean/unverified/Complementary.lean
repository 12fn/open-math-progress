import Scratch

namespace FourPositiveCubes

theorem cube_injective_mod_prime {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x^3) := by
  let : Fact p.Prime := ⟨hp⟩
  have inv (x : ZMod p) : (x^3)^(2*(p/3)+1) = x := by
    rw [← pow_mul, show 3*(2*(p/3)+1) = (p-1)*2+1 by omega, pow_succ,
      pow_mul]
    by_cases hx : x=0
    · simp [hx]
    · rw [show x^(p-1)=1 from ZMod.pow_card_sub_one_eq_one hx]
      simp
  intro x y h
  change x^3=y^3 at h
  calc
    x = (x^3)^(2*(p/3)+1) := (inv x).symm
    _ = (y^3)^(2*(p/3)+1) := by rw [h]
    _ = y := inv y

theorem divides_sum_of_divides_sum_cubes {p x y : ℕ} (hp : p.Prime)
    (h3 : p % 3 = 2) (h : p ∣ x^3+y^3) : p ∣ x+y := by
  have h' : (x : ZMod p)^3+(y : ZMod p)^3=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (x^3+y^3) p).mpr h
  have hxy : (x : ZMod p) = -(y : ZMod p) :=
    cube_injective_mod_prime hp h3 (by linear_combination h')
  apply (ZMod.natCast_eq_zero_iff (x+y) p).mp
  push_cast
  rw [hxy]
  simp

theorem no_complementary_pair {p w x y z : ℕ} (hp : p.Prime)
    (h3 : p % 3 = 2) (hw : 0 < w) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hc : p^3=w^3+x^3+y^3+z^3) : w+z ≠ p := by
  intro hwz
  have hw3 : 0 < w^3 := pow_pos hw _
  have hx3 : 0 < x^3 := pow_pos hx _
  have hy3 : 0 < y^3 := pow_pos hy _
  have hz3 : 0 < z^3 := pow_pos hz _
  have hxp : x < p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hyp : y < p := lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) (by omega)
  have hxycube : x^3+y^3=3*p*w*z := by
    rw [← hwz] at hc ⊢
    nlinarith [hc]
  have hpdvd : p ∣ x^3+y^3 := by
    rw [hxycube]
    exact ⟨3*w*z, by ring⟩
  obtain ⟨d, hd⟩ := divides_sum_of_divides_sum_cubes hp h3 hpdvd
  have hd0 : 0 < d := by
    by_contra h
    have : d=0 := by omega
    simp only [this, mul_zero] at hd
    omega
  have hd2 : d < 2 := by nlinarith [hp.pos]
  have hd1 : d=1 := by omega
  have hxy : x+y=p := by simpa only [hd1, mul_one] using hd
  have he1 : x^3+y^3+3*x*y*p=p^3 := by rw [← hxy]; ring
  have he2 : w^3+z^3+3*w*z*p=p^3 := by rw [← hwz]; ring
  have he : p*p^2=p*(3*(x*y+w*z)) := by nlinarith [he1,he2,hc]
  have hs : p^2=3*(x*y+w*z) := Nat.eq_of_mul_eq_mul_left hp.pos he
  have hdiv : 3 ∣ p^2 := ⟨x*y+w*z, hs⟩
  have hdiv' : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hdiv
  have := Nat.mod_eq_zero_of_dvd hdiv'
  omega

end FourPositiveCubes
