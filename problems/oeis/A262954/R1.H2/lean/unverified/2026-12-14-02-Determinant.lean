import JoinedUnit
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

def detZ (q b p a : ℕ) : ℤ :=
    (↑(q.lcm p/q:ℕ):ℤ) * (b:ℤ).bmod q - (↑(q.lcm p/p:ℕ):ℤ) * (a:ℤ).bmod p

theorem scale_bmod (hd : q∣L) (b : ℕ) :
    (↑(L/q:ℕ):ℤ) * (b:ℤ).bmod q ≡ ↑(L/q:ℕ)*b [ZMOD (L:ℤ)] := by
  have h : (b:ℤ).bmod q ≡ b [ZMOD (q:ℤ)] := Int.bmod_emod
  have hh : ((L/q:ℕ):ℤ)*q = L := by exact_mod_cast Nat.div_mul_cancel hd
  exact hh ▸ (Int.ModEq.mul_left' (c:=((L/q:ℕ):ℤ)) h)

theorem detZ_congr (ha : a≤p) (q b : ℕ) :
    detZ q b p a ≡ joined q b p (p-a) [ZMOD (q.lcm p:ℤ)] := by
  have he := (scale_bmod (Nat.dvd_lcm_left q p) b).sub (scale_bmod (Nat.dvd_lcm_right q p) a)
  apply he.trans
  have hh : ((q.lcm p/p:ℕ):ℤ)*p = q.lcm p := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right ..)
  rw [joined,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha,mul_sub,hh]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨1,?_⟩
  ring

theorem detZ_ne (hq : 0<q) (hp : 0<p) (hne : q≠p) (hb : b∈slice q W t)
    (ha : a∈slice p W t) : detZ q b p a ≠ 0 := by
  obtain ⟨_,h₁⟩ := mem_red.mp (mem_filter.mp (mem_filter.mp hb).1).1
  obtain ⟨hl,h₂⟩ := mem_red.mp (mem_filter.mp (mem_filter.mp ha).1).1
  have hc := numerator_unit hq hp h₁ h₂ hl.le
  intro h
  have he := (detZ_congr hl.le q b).symm
  rw [h] at he
  have hd : q.lcm p ∣ joined q b p (p-a) := by
    exact_mod_cast Int.modEq_zero_iff_dvd.mp he
  have ht : spacing q p ∣ q.lcm p := by rw [← spacing_mul hq hp];exact dvd_mul_left ..
  have hh := hc.gcd_eq_one
  rw [Nat.gcd_eq_left (ht.trans hd)] at hh
  exact (spacing_large hq hp hne).ne hh.symm

theorem scaled_narrow (hl : 0<L) (hd : q∣L) (hb : b∈band q W) :
    W*((↑(L/q:ℕ):ℤ)*(b:ℤ).bmod q).natAbs < 2*L := by
  have hh := Nat.pos_of_dvd_of_pos hd hl
  have hu := Nat.mul_lt_mul_of_pos_left (mem_filter.mp hb).2
    (Nat.div_pos (Nat.le_of_dvd hl hd) hh)
  rw [mul_left_comm (L/q) 2,Nat.div_mul_cancel hd] at hu
  rw [Int.natAbs_mul,Int.natAbs_natCast,mul_left_comm]
  exact hu

theorem detZ_small (hq : 0<q) (hp : 0<p) (hb : b∈slice q W t) (ha : a∈slice p W t) :
    W*(detZ q b p a).natAbs < 4*q.lcm p := by
  have hl := Nat.lcm_pos hq hp
  have h₁ := scaled_narrow hl (Nat.dvd_lcm_left ..) (mem_filter.mp (mem_filter.mp hb).1).2
  have h₂ := scaled_narrow hl (Nat.dvd_lcm_right ..) (mem_filter.mp (mem_filter.mp ha).1).2
  rw [detZ]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left W (Int.natAbs_sub_le ..))
  rw [mul_add]
  omega

end
end A262954.Window

