import RotatePart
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

theorem turn_image (hp : 0<p) (hr : r^4 ≡ 1 [MOD p]) (n : ℕ) :
    (blocked n p).image (fun y => r*y%p) = blocked n p ∧
    Set.InjOn (fun y => r*y%p) (blocked n p) := by
  have hi : Set.InjOn (fun y => r*y%p) (blocked n p) := by
    have hc : p.Coprime r := (Nat.coprime_of_mul_modEq_one (r^3)
      (show r*r^3 ≡ 1 [MOD p] by rwa [← pow_succ'])).symm
    intro x hx y hy h
    have he := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (show r*x ≡ r*y [MOD p] from h)
    exact he.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)
  refine ⟨eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_image_of_injOn hi).ge,hi⟩
  intro y hy
  have hm : r%p ≡ r [MOD p] := Nat.mod_mod ..
  have hu : r%p ∈ rotations p 1 := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
    (hm.pow 4).trans hr,Nat.modEq_one⟩
  simpa only [Nat.mod_mul_mod] using rotate_mem hp hu hy

theorem turn_amp (hp : 0<p) (hr : r^4 ≡ 1 [MOD p]) (n a : ℕ) :
    rootAmp n p (r*a) = rootAmp n p a := by
  obtain ⟨he,hi⟩ := turn_image hp hr n
  rw [rootAmp,rootAmp,rootAvg,rootAvg]
  apply congrArg (· / ((blocked n p).card:ℂ))
  conv_rhs => rw [← he,sum_image hi]
  refine sum_congr rfl fun x _ => ?_
  have hm : r*x%p ≡ r*x [MOD p] := Nat.mod_mod ..
  rw [psi_eq hp (hm.mul_left a),mul_comm r a,mul_assoc]

theorem amp_mod (hp : 0<p) (h : a ≡ b [MOD p]) (n : ℕ) :
    rootAmp n p a = rootAmp n p b := by
  unfold rootAmp rootAvg
  simp_rw [fun x => psi_eq hp (h.mul_right x)]

theorem shift_mod (hg : 0<g) (hm : 0 < m) (h : x ≡ y [MOD m]) :
    ∃ j<g, x ≡ y+j*m [MOD g*m] := by
  let z := x+(g*m-1)*y
  have he : y+z=x+g*m*y := by
    unfold z
    rw [show y+(x+(g*m-1)*y)=x+((g*m-1)+1)*y by ring,
      Nat.sub_add_cancel (Nat.mul_pos hg hm)]
  have hy : g*m*y ≡ 0 [MOD g*m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  have hv : y+z ≡ x [MOD g*m] := by rw [he]; simpa using hy.add_left x
  have hd : m∣z := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel' y
    rw [add_zero]
    exact (hv.of_dvd (dvd_mul_left ..)).trans h
  obtain ⟨k,hk⟩ := hd
  refine ⟨k%g,Nat.mod_lt _ hg,hv.symm.trans ?_⟩
  rw [hk,mul_comm m k]
  exact ((show k ≡ k%g [MOD g] from (Nat.mod_mod ..).symm).mul_right' m).add_left _

end
end A262954.Window

