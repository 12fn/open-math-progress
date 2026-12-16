import FloorMix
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

def longEnough (n W : ℕ) (α β u ε : ℝ) :=
    ∀ d ∈ transition (spanT n), floorSum (fun i => mix n W d α β i - u) (height n) ε

theorem masked_lower (hn : 40000000<n) (hr : r<height n) (he : 0≤ε)
    (hf : longEnough n W α β u ε) (m : ℕ) :
    floorSum (fun i => (blend n m W r α β i).re - 2*u*Wide.square n r i)
        (height n) ((2+peak m)*ε) := by
  intro a b ha hb
  rw [sum_congr rfl (fun i hi => blend_eq hn ((mem_Ico.mp hi).2.trans_le hb) α β u W m r),sum_comm]
  apply le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (Wide.mass_plus
     (span_big hn) (Wide.setup hn).upper m) he))
  rw [sum_mul,← sum_neg_distrib]
  exact sum_le_sum fun d hd => (((hf d hd).square hr).taper hn hd m) a b ha hb

def combine (n m W q r : ℕ) (α β : ℝ) :=
    smear W (length n) q (blend n m W r α β) 0

theorem combine_lower (hn : 40000000<n) (hr : r<height n) (hu : 0≤u) (he : 0≤ε)
    (hf : longEnough n W α β u ε) (hw : 0<W) (ha : length n + q*W≤height n) (m : ℕ) :
    length n*u/108 - (2+peak m)*ε ≤ (combine n m W q r α β).re := by
  apply Wide.smear_lower hw (by omega : 0+length n+q*W≤height n)
  intro b hb
  have h := masked_lower hn hr he hf m b (b+length n) (by omega) hb
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,sum_sub_distrib,← mul_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left (Wide.spread hn b r) hu]

def leak (n m q : ℕ) :=
    4*(height n*limit n*(3/4:ℝ)^m + boxCharge n m q (length n))

theorem sample_bound (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hr : uniqueAt n (height n) r) (ht : r<height n) (hc : c=1 ∨ c=2)
    (hw : grid n ≤ W) (hj : 8*(2+4*N m)*W ≤ height n)
    (ha : length n+q*W ≤ height n) (hq : 2+4*N m+3≤q) :
    ‖smear W (length n) q (mask (Wide.square n r) (current c n m W)) 0‖ ≤ leak n m q := by
  have hp := Wide.square_poly ht
  have h := masked_total hn hs hr (by simp [Wide.square]) hp hc ((Wide.grid_pos n).trans hw) ha m
  have he (i) (hi : i<height n) :
      mask (Wide.square n r) (Wide.signal c n (spanT n) m) i =
      mask (Wide.square n r) (current c n m W) i +
      mask (Wide.square n r) (Wide.layer (highBand W) c n (height n) (spanT n) m) i := by
    rw [mask,mask,mask,Wide.ribbon (Wide.setup hn) hi c m W,mul_add];rfl
  rw [smear_congr he (by omega : 0+length n+q*W≤height n),Spectrum.smear_add] at h
  have hh := (norm_sub_le ..).trans (add_le_add h (discard hn hs hp hw hj ha hq c))
  rw [add_sub_cancel_right,← mul_add] at hh
  exact hh

end
end A262954.Window
