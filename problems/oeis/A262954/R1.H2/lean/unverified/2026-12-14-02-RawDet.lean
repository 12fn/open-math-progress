import DetUnique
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

theorem raw_det (hq : 0<q) (hp : 0<p) (b a : ℕ) :
    (q.gcd p:ℤ)*detZ q b p a =
      (p:ℤ)*(b:ℤ).bmod q - (q:ℤ)*(a:ℤ).bmod p := by
  rw [detZ,ratio_left hq hp,ratio_right hq hp,mul_sub,← mul_assoc,← mul_assoc,
    ← Nat.cast_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]

theorem raw_mod (hq : 0<q) (hp : 0<p) (b a : ℕ) :
    (q.gcd p:ℤ)*detZ q b p a ≡ ↑(p*b:ℕ) [ZMOD (q:ℤ)] := by
  rw [raw_det hq hp,Nat.cast_mul]
  have he : (b:ℤ).bmod q ≡ b [ZMOD (q:ℤ)] := Int.bmod_emod
  have hm : (q:ℤ)*(a:ℤ).bmod p ≡ 0 [ZMOD (q:ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  simpa using (he.mul_left (p:ℤ)).sub hm

theorem det_swap (q b p a : ℕ) : detZ p a q b = -detZ q b p a := by
  rw [detZ,detZ,Nat.lcm_comm,neg_sub]

theorem det_right (hq : 0<q) (hp : 0<p) (ha : a∈slice p W t) (hy : y∈slice p W t)
    (he : detZ q b p a=detZ q b p y) : a=y := by
  have hh := raw_det hq hp b a
  rw [he,raw_det hq hp] at hh
  have hl := mul_left_cancel₀ (by positivity : (q:ℤ)≠0) (sub_right_inj.mp hh)
  apply slice_eq ha hy
  rw [hl,sub_self,Int.natAbs_zero]

theorem det_den (hq : 0<q) (hp : 0<p) (hr : 0<r) (hb : q.Coprime b)
    (he : detZ q b p a=detZ q b r y) (hg : q.gcd p=q.gcd r) (hj : p/q=r/q) :
    p=r := by
  have hh := raw_mod hq hp b a
  rw [he,hg] at hh
  have hv := Int.natCast_modEq_iff.mp (hh.symm.trans (raw_mod hq hr b y))
  have hs : p%q=r%q := Nat.ModEq.cancel_right_of_coprime hb.gcd_eq_one hv
  exact (Nat.mod_add_div p q).symm.trans (by rw [hs,hj,Nat.mod_add_div])

end
end A262954.Window

