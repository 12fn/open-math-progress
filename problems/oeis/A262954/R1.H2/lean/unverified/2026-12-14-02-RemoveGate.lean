import FullBand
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
open Majority (row)

theorem oriented.dark_bound (hv : oriented α β) (hn : 40000000<n)
    (hs : shallow n (2*spanT n)) (hw : grid n ≤ W) (hj : 8*(2+4*N m)*W ≤ height n)
    (ha : A+q*W ≤ height n) (hq : 2+4*N m+3≤q) :
    ‖smear W A q (fun i => dark n m W i α β) 0‖ ≤ 2*boxCharge n m q A := by
  have hH : 0<height n := by have := Wide.height_pos hn;omega
  have hh : 0<W := (Wide.grid_pos n).trans hw
  have hp : Poly 1 (height n) 2 1 (fun _ => 1) := Majority.Poly.const (by norm_num)
  have he (d) (hd : d ∈ roughSet 2 (2*spanT n)) :
      ‖smear W A q (fun i => (factor α β d:ℂ)*
        chan (highBand W) 2 n (height n) (spanT n) m d i) 0‖ ≤
      2 * (priceTag q 0 * Majority.price m * ∑ a ∈ sites 2 n d, pay W (56*d) a A q 0) := by
    have hb := wrap_bound (Wide.setup hn) hp hh (Wide.odd_mem.mp hd).1 hH hj
      (show A≤height n by omega) hq 2
    have hk (g : ℕ → ℂ) : mask (fun _ => 1) g = g := by funext i; simp [mask]
    rw [hk,one_mul] at hb
    rw [smear_mul,_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hv.factor_bound d) hb (norm_nonneg _) (by norm_num)
  unfold dark
  rw [smear_sum]
  apply ((norm_sum_le ..).trans (sum_le_sum he)).trans
  rw [← mul_sum,← mul_sum]
  have := priceTag_nn q 0
  have hh' : 0≤Majority.price m := by unfold Majority.price;positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (paid_bound hn hs le_rfl hw (by simpa using ha : 0+A+q*W ≤ height n) 2)
    (by positivity)) (by norm_num)

theorem oriented.lit_bound (hv : oriented α β) (hn : 40000000<n)
    (hs : shallow n (2*spanT n)) (hg : grid n ≠ 1) (hm : m+2≤4*bits n) :
    ‖smear (width n m) (length n) (cycles m) (fun i => lit n m (width n m) i α β) 0‖ ≤
      budget n + 4*height n*limit n*(3/4:ℝ)^m := by
  obtain ⟨hw,hh,ha,_⟩ := tuned hg hm
  have he (i) (hi : i<height n) := full_split hn hi m (width n m) α β
  have h := hv.actual_total hn hs ((Wide.grid_pos n).trans hw) ha m
  rw [smear_congr he (by omega : 0+length n+cycles m*width n m≤height n),Spectrum.smear_add] at h
  have hh' := (norm_sub_le ..).trans (add_le_add h (hv.dark_bound hn hs hw hh ha (depth _)))
  rw [add_sub_cancel_right] at hh'
  apply hh'.trans
  have hd := leak_decay n m
  unfold leak at hd
  linarith only [hd]

end
end A262954.Window
