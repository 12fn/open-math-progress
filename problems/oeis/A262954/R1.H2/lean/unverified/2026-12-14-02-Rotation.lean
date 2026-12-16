import SharedRoot
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def rotations (p l : ℕ) := (range p).filter fun r => r^4 ≡ 1 [MOD p] ∧ r ≡ 1 [MOD l]

theorem root_unit (hd : e∣p) (hc : e.Coprime (8*n+1)) (hy : y∈blocked n p) :
    e.Coprime (8*y^4) := by
  have ht := (mem_filter.mp hy).2.of_dvd hd
  apply Nat.coprime_of_dvd
  intro v hv he h
  exact hv.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd he ((ht.dvd_iff he).mp h))

theorem root_unit' (hd : e∣p) (hc : e.Coprime (8*n+1)) (hy : y∈blocked n p) :
    e.Coprime y :=
  (root_unit hd hc hy).of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self y (by decide)) 8)

theorem solve_mul (he : 0<e) (hc : e.Coprime y) (x : ℕ) : ∃ r, r*y ≡ x [MOD e] := by
  haveI : NeZero e := ⟨he.ne'⟩
  refine ⟨((x:ZMod e)*(y:ZMod e)⁻¹).val,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,mul_assoc,
    mul_comm _ (y:ZMod e),ZMod.coe_mul_inv_eq_one y hc.symm,mul_one]

theorem rotation_power (hd : e∣p) (hc : e.Coprime (8*n+1)) (hy : y∈blocked n p)
    (hx : x∈blocked n p) (hr : r*y ≡ x [MOD e]) : r^4 ≡ 1 [MOD e] := by
  apply Nat.ModEq.cancel_left_of_coprime (root_unit hd hc hy).gcd_eq_one
  rw [mul_one,mul_assoc,mul_comm (y^4),← mul_pow]
  exact ((hr.pow 4).mul_left _).trans (((mem_filter.mp hx).2.of_dvd hd).trans
    ((mem_filter.mp hy).2.of_dvd hd).symm)

theorem rotate_mem (hp : 0<p) (hr : r∈rotations p l) (hy : y∈blocked n p) :
    r*y%p ∈ blocked n p := by
  have hm : r*y%p ≡ r*y [MOD p] := Nat.mod_mod ..
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), ((hm.pow 4).mul_left _).trans ?_⟩
  rw [mul_pow]
  have he := (mem_filter.mp hr).2.1.mul_right (y^4)
  rw [one_mul] at he
  exact (he.mul_left _).trans (mem_filter.mp hy).2

end
end A262954.Window

