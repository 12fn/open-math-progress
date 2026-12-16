import Deficit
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

def cycles (m : ℕ) := 32*(m+2)
def width (n m : ℕ) := height n / (8*cycles m)

theorem depth (m : ℕ) : 2+4*N m+3 ≤ cycles m := by unfold cycles N;omega

theorem tuned (hg : grid n ≠ 1) (hm : m+2≤4*bits n) :
    grid n ≤ width n m ∧ 8*(2+4*N m)*width n m≤height n ∧
    length n+cycles m*width n m≤height n ∧ height n<16*cycles m*width n m := by
  have hp := Wide.grid_pos n
  have hb : 0<bits n := Nat.succ_pos _
  have hc : 0<8*cycles m := by unfold cycles;positivity
  have hu : 8*cycles m≤1024*bits n := by unfold cycles;omega
  have h₁ : grid n≤width n m := by
    rw [width,Nat.le_div_iff_mul_le hc,mul_comm]
    exact (Nat.mul_le_mul_right _ hu).trans (Wide.grid_bound hg)
  have h₂ : 8*cycles m*width n m≤height n := by rw [mul_comm];exact Nat.div_mul_le_self .. 
  have h₃ : height n < 1024*bits n*(2*grid n) := by
    apply (Nat.lt_mul_div_succ (height n) (by positivity : 0<1024*bits n)).trans_le
    have h : height n/(1024*bits n) ≤ grid n := le_max_right _ _
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨h₁,(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (show 2+4*N m ≤ cycles m by
    have := depth m;omega))).trans h₂,?_,?_⟩
  · have he := Wide.total n
    rw [Wide.order,if_neg hg,mul_assoc 512] at he
    rw [mul_assoc 8] at h₂
    rw [mul_assoc, mul_left_comm (bits n)] at h₃
    omega
  have hv : height n < 8*cycles m*(2*width n m) := by
    apply (Nat.lt_mul_div_succ (height n) hc).trans_le
    exact Nat.mul_le_mul_left _ (show width n m+1≤2*width n m by omega)
  exact hv.trans_eq (by ring)

theorem price_decay (m : ℕ) :
    priceTag (cycles m) 0 * Majority.price m * (3/4:ℝ)^(cycles m) ≤ (3/4:ℝ)^m := by
  induction m with
  | zero => norm_num [priceTag,cycles,Majority.price,N]
  | succ m ih =>
    have h₂ : Majority.price (m+1) = 16*Majority.price m := by
      unfold Majority.price N
      rw [show 2*(m+1)+1=2*m+1+2 by omega,pow_add]
      ring
    have h₁ : priceTag (cycles m + 32) 0 ≤ 2 * priceTag (cycles m) 0 := by
      unfold priceTag cycles;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]
    rw [h₂,show cycles (m+1) = cycles m+32 by unfold cycles;omega,pow_add,pow_succ _ m]
    have h₃ : 0 ≤ Majority.price m := by unfold Majority.price;positivity
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
      (by positivity)).trans
    calc
      _ = (priceTag (cycles m) 0 * Majority.price m * (3/4:ℝ)^(cycles m)) *
          (32*(3/4:ℝ)^32) := by ring
      _ ≤ _ := mul_le_mul ih
         (by norm_num) (by positivity) (by positivity)

end
end A262954.Window
