import DetRes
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
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}

theorem orbit_pos (hp : 0<p) (n : ℕ) : 0<(orbit n p).card := by
  have h : 1%p ≡ 1 [MOD p] := Nat.mod_mod ..
  exact card_pos.mpr ⟨1%p,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
    by simpa using h.pow 4,h.of_dvd (Nat.gcd_dvd_left ..)⟩⟩

theorem share_sum (hq : 0<q) (hp : 0<p) (ha : a≤p) (n b : ℕ) :
    ∑ j∈range (q.gcd p),shareAt n q b p a j = 1 := by
  unfold shareAt
  rw [← sum_div,← Nat.cast_sum,mult_sum hq hp ha]
  exact div_self (by exact_mod_cast (orbit_pos hp n).ne')

theorem joint_weighted (hq : 0<q) (hp : 0<p) (ha : a≤p) (n b : ℕ) :
    jointAmp n q b p a =
    ∑ j∈range (q.gcd p), (shareAt n q b p a j:ℂ) * atShift n q b p a j := by
  let f (r) := rootAmp n (q.lcm p) (joined q b p ((p-a)*r))
  have hm (r) (hr : r∈orbit n p) : pickShift n q b p a r ∈ range (q.gcd p) :=
    mem_range.mpr (pickShift_spec hq hp ha hr b).1
  rw [jointAmp,← sum_fiberwise_of_maps_to hm f,sum_div]
  refine sum_congr rfl fun j _ => ?_
  have he (r) (hr : r ∈ (orbit n p).filter (fun r => pickShift n q b p a r = j)) :
      f r = atShift n q b p a j := by
    obtain ⟨hr,h⟩ := mem_filter.mp hr
    rw [← h]
    exact (pickShift_spec hq hp ha hr b).2
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,shareAt,multAt,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast,div_mul_eq_mul_div]

theorem joint_real (hq : 0<q) (hp : 0<p) (ha : a≤p) (n b : ℕ) :
    (jointAmp n q b p a).re =
    ∑ j∈range (q.gcd p), shareAt n q b p a j * (atShift n q b p a j).re := by
  rw [joint_weighted hq hp ha,Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

theorem joint_one (hq : 0<q) (hp : 0<p) (ha : a≤p) (hc : q.Coprime p) (n b : ℕ) :
    jointAmp n q b p a = zAmp n (q*p) (detZ q b p a) := by
  have hh := share_sum hq hp ha n b
  rw [hc.gcd_eq_one,sum_range_one] at hh
  rw [joint_weighted hq hp ha,hc.gcd_eq_one,sum_range_one,hh,atShift,hc.lcm_eq_mul]
  simp

end
end A262954.Window

