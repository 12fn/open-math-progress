import Rotation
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

theorem rotate_inj (he : p=l*e) (hc : e.Coprime (8*n+1)) (hl : l∣8*n+1)
    (hy : y∈blocked n p) : Set.InjOn (fun r => r*y%p) (rotations p l) := by
  intro r hr s hs h
  have hd : e∣p := by rw [he]; exact dvd_mul_left ..
  have h₁ : r ≡ s [MOD l] := (mem_filter.mp hr).2.2.trans (mem_filter.mp hs).2.2.symm
  have h₂ := Nat.ModEq.cancel_right_of_coprime (root_unit' hd hc hy).gcd_eq_one
    ((show r*y ≡ s*y [MOD p] from h).of_dvd hd)
  have h₃ := (Nat.modEq_and_modEq_iff_modEq_mul (hc.of_dvd_right hl).symm).mp ⟨h₁,h₂⟩
  rw [← he] at h₃
  exact h₃.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hr).1)
    (mem_range.mp (mem_filter.mp hs).1)

theorem rotate_image (hp : 0<p) (he : p=l*e) (hc : e.Coprime (8*n+1)) (hl : l∣8*n+1)
    (hs : Squarefree l) (hy : y∈blocked n p) :
    (rotations p l).image (fun r => r*y%p) = blocked n p := by
  apply Subset.antisymm (image_subset_iff.mpr fun r hr => rotate_mem hp hr hy)
  intro x hx
  have hd : e∣p := by rw [he]; exact dvd_mul_left ..
  have hb : l∣p := by rw [he]; exact dvd_mul_right ..
  have h₀ := Nat.pos_of_dvd_of_pos hd hp
  have h₁ := Nat.pos_of_dvd_of_pos hb hp
  have h₂ := (hc.of_dvd_right hl).symm
  obtain ⟨k,hk⟩ := solve_mul h₀ (root_unit' hd hc hy) x
  let r := Nat.chineseRemainder h₂ 1 k
  have hr : (r:ℕ)<p := by rw [he]; exact Nat.chineseRemainder_lt_mul h₂ _ _ h₁.ne' h₀.ne'
  have hm : (r:ℕ)^4 ≡ 1 [MOD p] := by
    rw [he,← Nat.modEq_and_modEq_iff_modEq_mul h₂]
    exact ⟨by simpa using r.property.1.pow 4,
      (r.property.2.pow 4).trans (rotation_power hd hc hy hx hk)⟩
  have hv : (r:ℕ)*y ≡ x [MOD p] := by
    rw [he,← Nat.modEq_and_modEq_iff_modEq_mul h₂]
    exact ⟨(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (root_divides hb hl hs hy) _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (root_divides hb hl hs hx)).symm,
      (r.property.2.mul_right _).trans hk⟩
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr hr,hm,r.property.1⟩,
    Eq.trans (show (r:ℕ)*y%p=x%p from hv) (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1))⟩

def orbit (n p : ℕ) := rotations p (p.gcd (8*n+1))

theorem orbit_bij (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hs : Squarefree (p.gcd (8*n+1))) (hy : y∈blocked n p) :
    (orbit n p).image (fun r => r*y%p) = blocked n p ∧
    Set.InjOn (fun r => r*y%p) (orbit n p) := by
  obtain ⟨e,he⟩ := Nat.gcd_dvd_left p (8*n+1)
  have hc := gcd_rest hw hd ho (mem_filter.mp hy).2 he rfl
  exact ⟨rotate_image (by omega) he hc (Nat.gcd_dvd_right ..) hs hy,
    rotate_inj he hc (Nat.gcd_dvd_right ..) hy⟩

end
end A262954.Window

