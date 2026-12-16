import TB
namespace OMA.A274721.Interpolation.Combination
noncomputable section
open Polynomial
variable {n d h s r k l D : ℕ} {c : GaussianInt} {P Q : ℂ[X]}

theorem shifted_delta (s r : ℕ) (c : GaussianInt) :
    delta s (J^r*c) = delta (s+r) c := by
  rw [delta,delta,twist,twist,star_mul,star_pow,map_mul,map_mul,map_pow,map_pow,
    pow_add,α,div_pow,div_pow]
  by_cases h : ι c = 0
  · simp [h]
  have h₁ := pi_ne
  have h₂ := pibar_ne
  field_simp

def liftPoly (s r : ℕ) (f : Col l ↪ Row k D) :=
  C ((ι (star J)^(l-1) * ι J^r)^(selected f).card) * minorPoly s f

def number (s r : ℕ) (f : Col l ↪ Row k D) (c : GaussianInt) :=
  ((mat s l k D (J^r*c)).submatrix f id).det

theorem scale (s r : ℕ) (f : Col l ↪ Row k D) (hc : c ≠ 0) :
    ι (number s r f c) = ι c ^ (selected f).card * (liftPoly s r f).eval (delta (s+r) c) := by
  have nj : J ≠ 0 := by decide
  rw [number,minor_scale _ _ (mul_ne_zero (pow_ne_zero _ nj) hc),shifted_delta,
     map_mul,map_pow,liftPoly,eval_mul,eval_C]
  ring

def denom (s r : ℕ) (f : Col l ↪ Row k D) : GaussianInt :=
  17 ^ Shifted.charge l r (selected f).card * (Layers.divisor s l k D : GaussianInt)

theorem denom_ne (s r : ℕ) (f : Col l ↪ Row k D) : denom s r f ≠ 0 := by
  have h : 0 < Layers.divisor s l k D := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Finset.mem_filter.mp hp).2.1.pos _
  exact mul_ne_zero (pow_ne_zero _ (by decide : (17:GaussianInt) ≠ 0))
    (Nat.cast_ne_zero.mpr h.ne')

def normalized (s r : ℕ) (f : Col l ↪ Row k D) :=
  C (ι (denom s r f))⁻¹ * liftPoly s r f

theorem integral_normalized (s r : ℕ) (f : Col l ↪ Row k D) :
    IntegralAt (s+r) (selected f).card (normalized s r f) :=
  integral_of_divisor (denom_ne s r f) (number s r f) (fun _ hc => scale s r f hc)
    (fun c _ => Layers.joint s r c f)

theorem normalized_deg (s r : ℕ) (f : Col l ↪ Row k D) :
    (normalized s r f).natDegree ≤ (selected f).card :=
  (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans (minor_deg s f))

end
end OMA.A274721.Interpolation.Combination
