import Amp
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

open Majority (spanT span_upper precision)
open Wide (grid height)
open Spectrum (bits)

def ceiling (n : ℕ) := 6144*bits n*grid n

theorem reach (n : ℕ) : 8*n+1≤ceiling n^4 := by
  have ht := Wide.grid_large n
  rw [ceiling,show 6144*bits n*grid n = 2*(3072*bits n*grid n) by ring,mul_pow]
  omega

theorem ceiling_height (n : ℕ) : height n ≤ ceiling n := by
  have h := Wide.upper4 n
  exact le_of_not_gt fun he => by
    have hh := Nat.pow_le_pow_left he.le 4
    have ht := reach n
    omega

theorem span_bit (hn : 40000000<n) (hx : X≤2*spanT n) :
    X ≤ 2^(bits n+1) := by
  have := span_upper hn
  have h : 8*n+1≤2^bits n := precision n
  rw [pow_succ]
  omega

theorem span_dist (hn : 40000000<n) (hx : X≤2*spanT n) :
    28*X<2^(bits n+6)*grid n := by
  have h := span_bit hn hx
  rw [pow_succ] at h
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Wide.grid_pos n))
  rw [pow_add]
  have : 0<2^bits n := by positivity
  omega

theorem amp_scale (n : ℕ) :
    8*(ceiling n:ℝ)/grid n + 4*((↑(bits n+6:ℕ):ℝ)+1) ≤ 49200*bits n := by
  have hg := Wide.grid_pos n
  have hb : 1≤bits n := Nat.succ_pos _
  have hl : (1:ℝ) ≤ bits n := by exact_mod_cast hb
  rw [ceiling,Nat.cast_mul,← mul_assoc,mul_div_cancel_right₀ _ (by positivity : (grid n:ℝ)≠0)]
  push_cast;linarith

end
end A262954.Window
