import Tune
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)

theorem leak_decay (n m : ℕ) :
    leak n m (cycles m) ≤ 8*height n*limit n*(3/4:ℝ)^m := by
  have hl : (length n:ℝ) ≤ height n := by
    exact_mod_cast (show length n ≤ height n by have := Wide.total n;omega)
  have hp := limit_nonneg n
  have he : boxCharge n m (cycles m) (length n) ≤ height n*limit n*(3/4:ℝ)^m := by
    unfold boxCharge
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (price_decay m)
      (show (0:ℝ)≤length n*limit n by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hp) (by positivity))
  unfold leak
  linarith only [he]

def laps (j : ℕ) := 3*(j+14)

theorem laps_bound (j : ℕ) : (2:ℝ)^j*(3/4:ℝ)^(laps j) ≤ 1/16384 := by
  rw [laps,pow_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤(3/4:ℝ)^3)
    (by norm_num : (3/4:ℝ)^3≤1/2) (j+14)
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤2^j)).trans
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num

theorem total_leak (hu : 0≤u) (hj : (|α|+|β|)*limit n ≤ 2^j*u) :
    (|α|+|β|)*leak n (laps j) (cycles (laps j)) ≤ height n*u/2048 := by
  apply (mul_le_mul_of_nonneg_left (leak_decay n (laps j))
    (by positivity : 0≤|α|+|β|)).trans
  calc
    _ = 8*height n*((|α|+|β|)*limit n)*(3/4:ℝ)^(laps j) := by ring
    _ ≤ 8*height n*(2^j*u)*(3/4:ℝ)^(laps j) := by gcongr
    _ = (8*height n*u)*((2:ℝ)^j*(3/4:ℝ)^(laps j)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (laps_bound j)
      (by positivity : (0:ℝ)≤8*height n*u)).trans_eq (by ring)

def gapSize (n m : ℕ) (u : ℝ) := height n*u/(512*(2+peak m))

theorem narrow (hn : 40000000<n) (hf : ¬GoalAt n) (hs : shallow n (2*spanT n))
    (hg : grid n ≠ 1) (hm : laps j + 2 ≤ 4*bits n) (hu : 0<u)
    (hj : (|α|+|β|)*limit n ≤ 2^j*u) :
    Deficit n (width n (laps j)) α β u (gapSize n (laps j) u) := by
  obtain ⟨hw,hh,ha,_⟩ := tuned hg hm
  have hv := Wide.peak_nn (laps j)
  have hp : (0:ℝ)<height n := by exact_mod_cast (show 0<height n by have := Wide.height_pos hn;omega)
  refine deficit hn hf hs hw hh ha (depth _) hu.le (by unfold gapSize;positivity) ?_
  have h₀ : (2+peak (laps j))*gapSize n (laps j) u = height n*u/512 := by
    unfold gapSize
    field_simp
  rw [h₀]
  have h : (height n:ℝ) ≤ 2*length n := by exact_mod_cast Wide.length_large n
  linarith only [mul_le_mul_of_nonneg_right h hu.le,total_leak hu.le hj,mul_pos hp hu]

end
end A262954.Window
