import Determinant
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

theorem ratio_left (hq : 0<q) (hp : 0<p) : q.lcm p/q = p/q.gcd p := by
  rw [← spacing_mul hq hp,spacing,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel_left _ hq]

theorem ratio_right (hq : 0<q) (hp : 0<p) : q.lcm p/p = q/q.gcd p := by
  rw [Nat.lcm_comm,ratio_left hp hq,Nat.gcd_comm]

theorem slice_diff (hg : 0<g) (hd : g∣q) (hw : 4*g≤W)
    (hb : b∈slice q W t) (ha : a∈slice q W t) :
    ((b:ℤ).bmod q - (a:ℤ).bmod q).natAbs < q/g := by
  apply Nat.lt_of_mul_lt_mul_left (a:=W)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left W (Int.natAbs_sub_le ..))
  rw [mul_add]
  have h₁ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).2).2
  have h₂ := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).2).2
  have h₃ := Nat.mul_le_mul_right (q/g) hw
  rw [mul_assoc,Nat.mul_div_cancel' hd] at h₃
  omega

theorem slice_eq (hb : b∈slice q W t) (ha : a∈slice q W t)
    (hh : ((b:ℤ).bmod q - (a:ℤ).bmod q).natAbs = 0) : b=a := by
  have h₁ : (b:ℤ).bmod q ≡ b [ZMOD (q:ℤ)] := Int.bmod_emod
  have h₂ : (a:ℤ).bmod q ≡ a [ZMOD (q:ℤ)] := Int.bmod_emod
  rw [show (b:ℤ).bmod q=(a:ℤ).bmod q by omega] at h₁
  exact (Int.natCast_modEq_iff.mp (h₁.symm.trans h₂)).eq_of_lt_of_lt
    (mem_red.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
    (mem_red.mp (mem_filter.mp (mem_filter.mp ha).1).1).1

theorem detZ_unique (hq : 0<q) (hp : 0<p) (hw : 4*q.gcd p≤W)
    (hb : b∈slice q W t) (ha : a∈slice p W t) (hx : x∈slice q W t) (hy : y∈slice p W t)
    (he : detZ q b p a = detZ q x p y) : b=x ∧ a=y := by
  have hg := Nat.gcd_pos_of_pos_left p hq
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h₁ := slice_diff hg (Nat.gcd_dvd_left ..) hw hb hx
  have h₂ := slice_diff hg (Nat.gcd_dvd_right ..) hw ha hy
  rw [detZ,detZ,ratio_left hq hp,ratio_right hq hp] at he
  have hv : ((p/q.gcd p:ℕ):ℤ)*((b:ℤ).bmod q-(x:ℤ).bmod q) =
      ((q/q.gcd p:ℕ):ℤ)*((a:ℤ).bmod p-(y:ℤ).bmod p) := by
    rw [mul_sub,mul_sub];omega
  have ht := congrArg Int.natAbs hv
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at ht
  constructor
  · apply slice_eq hb hx
    by_contra! hz
    exact h₁.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz)
      (hc.dvd_of_dvd_mul_left (by rw [ht]; exact dvd_mul_right ..)))
  apply slice_eq ha hy
  by_contra! hz
  exact h₂.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz)
    (hc.symm.dvd_of_dvd_mul_left (by rw [← ht];exact dvd_mul_right ..)))

end
end A262954.Window

