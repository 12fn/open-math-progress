import CircPrimitive4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma sq8 (a : ℤ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
  rw [sq, Int.mul_emod]
  have h : 0≤a%8 := Int.emod_nonneg _ (by decide)
  have h' : a%8<8 := Int.emod_lt_of_pos _ (by decide)
  interval_cases a%8 <;> decide

lemma zero8 {x y z u : ℤ} (h : 8 ∣ x^2+y^2+z^2+u^2) : (x:ZMod 2)=0 := by
  have hd : 2 ∣ x^2 := by
    have a := sq8 x
    have b := sq8 y
    have c := sq8 z
    have d := sq8 u
    omega
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow hd

lemma vanishes (h : 8 ∣ normSq w) : modQ 2 w=0 := by
  rw [normSq_def'] at h
  apply Quaternion.ext
  · exact zero8 h
  · exact zero8 (x:=w.imI) (y:=w.re) (z:=w.imJ) (u:=w.imK) (by convert h using 1; ring)
  · exact zero8 (x:=w.imJ) (y:=w.re) (z:=w.imI) (u:=w.imK) (by convert h using 1; ring)
  exact zero8 (x:=w.imK) (y:=w.re) (z:=w.imI) (u:=w.imJ) (by convert h using 1; ring)


end FourSquareRefinement.Circle
