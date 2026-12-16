import Wrap
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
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

def boxCharge (n m q A : ℕ) := priceTag q 0 * Majority.price m * (A * limit n * (3/4:ℝ)^q)

theorem discard (hn : 40000000<n) (hs : shallow n (2*spanT n)) (hf : Poly 1 (height n) j u f)
    (hw : grid n ≤ W) (hj : 8*(j+4*N m)*W ≤ height n)
    (ha : A+q*W ≤ height n) (hq : j+4*N m+3≤q) (c : ℕ) :
    ‖smear W A q (mask f (layer (highBand W) c n (height n) (spanT n) m)) 0‖ ≤
      u*boxCharge n m q A := by
  have hH : 0<height n := by have := Wide.height_pos hn;omega
  have hh : 0<W := (Wide.grid_pos n).trans hw
  have he : mask f (layer (highBand W) c n (height n) (spanT n) m) =
      (fun i => ∑ d ∈ roughSet 2 (2*spanT n),
        mask f (chan (highBand W) c n (height n) (spanT n) m d) i) := by
    funext i
    simp only [mask,Wide.layer,mul_sum]
  rw [he,smear_sum]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (s:=roughSet 2 (2*spanT n)) fun d hd =>
    wrap_bound (Wide.setup hn) hf hh (Wide.odd_mem.mp hd).1 hH hj
      (show A≤height n by omega) hq c).trans
  rw [← mul_sum]
  have := priceTag_nn q 0
  have := hf.nn
  have hh' : 0≤Majority.price m := by unfold Majority.price;positivity
  apply (mul_le_mul_of_nonneg_left (paid_bound hn hs le_rfl hw (by simpa using ha :
    0+A+q*W ≤ height n) c) (by positivity : 0≤priceTag q 0 * (u*Majority.price m))).trans_eq
  unfold boxCharge;ring

theorem four_height (hn : 40000000<n) :
    8*n+1≤(4*height n)^4 ∧ 4*height n≤2*spanT n := by
  have hl : n < (2*height n)^4 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,Nat.sqrt_lt'.symm,Nat.sqrt_lt'.symm]
    have := Wide.height_pos hn
    unfold height at *;omega
  have ht := (Wide.setup hn).upper
  have hh := Wide.upper4 n
  have hp : height n^2 ≤ height n^4 := Nat.pow_le_pow_right
    (by have := Wide.height_pos hn;omega) (by decide)
  rw [mul_pow] at hl ⊢
  refine ⟨by omega,?_⟩
  by_contra! he
  have hi := Nat.pow_le_pow_left he.le 2
  rw [mul_pow,mul_pow] at hi
  omega

theorem div_cost (hn : 40000000<n) (hs : shallow n (2*spanT n)) :
    ∑ i ∈ range (height n), LogBound.tau (res n i) ≤ height n * limit n := by
  obtain ⟨hl,hx⟩ := four_height hn
  have hp := Wide.height_pos hn
  have h₁ : range (height n) ⊆ Twist.indices n :=
    fun i hi => Twist.index_iff.mpr ((Wide.setup hn).lt (mem_range.mp hi))
  apply (sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => LogBound.tau_pos _)).trans
  apply (sum_le_sum (s:=Twist.indices n) fun i _ => thin_control (by unfold res;omega)
    (show 1<4*height n by omega) (show res n i ≤ (4*height n)^4 by unfold res;omega)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (thin_sum hl) (by norm_num : (0:ℝ)≤42^11)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (light_cost hn hs hx)
    (by positivity : (0:ℝ)≤2*↑(4*height n:ℕ))) (by norm_num : (0:ℝ)≤42^11)).trans
  have hb : (1:ℝ) ≤ 49200*Spectrum.bits n := by
    have hb : (1:ℝ) ≤ Spectrum.bits n := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ Spectrum.bits n)
    linarith
  unfold limit
  rw [← mul_assoc (height n:ℝ)]
  have := cost_nonneg n
  push_cast
  exact (le_of_eq (by ring)).trans (le_mul_of_one_le_right (by positivity) hb)

end
end A262954.Window
