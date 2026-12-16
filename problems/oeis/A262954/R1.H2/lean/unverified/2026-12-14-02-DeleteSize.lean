import PointEnergy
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

def windowAt (n w : ℕ) := width n (laps (64*w))
def marginAt (w : ℕ) := allowance (laps (64*w)) (scaleUp w) / 2
def deleteCap (b w : ℕ) := 2^(b/4-200*w)

theorem cycles_small (hw : 64≤w) : cycles (laps (64*w)) ≤ 2^w := by
  have hs := square_floor hw
  have hl := Nat.le_self_pow (by decide : 2≠0) w
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤w by omega)
  unfold cycles laps
  omega

theorem margin_min (hw : 64≤w) : 1/(2:ℝ)^(22*w) ≤ marginAt w := by
  have hh : 2*(512*cycles (laps (64*w))+1) ≤ 2^(2*w) := by
    have := cycles_small hw
    have h : 0<2^w := by positivity
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+11≤2*w))
    rw [pow_add];omega
  rw [marginAt,allowance,div_div]
  apply le_trans _ (div_le_div_of_nonneg_right (seed_floor hw) (by positivity))
  rw [div_div]
  have ht : (512*(cycles (laps (64*w)):ℝ)+1)*2 ≤ 2^(2*w) := by
    rw [mul_comm]
    exact_mod_cast hh
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
  rw [← pow_add,show 20*w+2*w=22*w by omega]

theorem LargeAt.width_min (g : LargeAt n w) :
    2^(bits n/4-4*w) ≤ windowAt n w := by
  have hw := g.wide
  have hb := g.linear
  have hv : 0 < 8*cycles (laps (64*w)) := by unfold cycles;omega
  rw [windowAt,width,Nat.le_div_iff_mul_le hv]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  apply le_trans _ g.hgt.le
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<32)
  apply le_trans _ g.lower
  have he : 3*(2^(bits n/4-4*w)*(8*cycles (laps (64*w)))) ≤ 2^(bits n/4-4*w+5+w) := by
    rw [pow_add,pow_add]
    have := Nat.mul_le_mul_left (2^(bits n/4-4*w)) (cycles_small hw)
    linarith only [this,show 0≤2^(bits n/4-4*w)*2^w by positivity]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 4)).trans
  rw [show (32:ℕ)=2^5 by decide,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end A262954.Window
