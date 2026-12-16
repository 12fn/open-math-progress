import CircScale4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma least_hit (hn : 0<n) (hm : LeastMultiplier n m) {x : Index n}
    (hw : 0 < normSq w) (ht : hit (value n x*w)) : (m:ℤ) ≤ normSq w := by
  have hh := hm.least (normSq w).toNat (by omega)
    ((multiple hn).mpr ⟨x,w,by omega,ht⟩)
  omega

lemma primitive_tail (hn : 0<n) (hm : LeastMultiplier n m) {x : Index n}
    (hw : normSq w=m) (ht : hit (value n x*w)) (hp : 1<p) : modQ p w≠0 := by
  intro hz
  obtain ⟨v,rfl⟩ := unmod hz
  rw [normSq_smul] at hw
  rw [mul_smul_comm] at ht
  have hp' : (1:ℤ)<p := by exact_mod_cast hp
  have hm' : (0:ℤ) < m := by exact_mod_cast hm.positive
  have hv : 0 < normSq v := by
    have := normSq_nonneg (a:=v)
    by_contra! HH
    rw [le_antisymm HH this,mul_zero] at hw
    omega
  have hh := least_hit hn hm hv ((hit_scale (show (p:ℤ)≠0 by omega) _).mp ht)
  have he : (1:ℤ)<(p:ℤ)^2 := by nlinarith
  nlinarith


end FourSquareRefinement.Circle
