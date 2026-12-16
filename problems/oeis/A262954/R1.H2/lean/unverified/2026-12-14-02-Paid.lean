import Collect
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

def pay (W P a A : ℕ) : ℕ → ℕ → ℝ
  | 0, b => ∑ i ∈ range A, kernelCap W P (b+i) a
  | q+1,b => pay W P a A q b / 2 +
     (∑ s ∈ range W, pay W P a A q (b+s))/(4*W)

theorem pay_nn (W P a A q b : ℕ) : 0 ≤ pay W P a A q b := by
  induction q generalizing b with
  | zero => exact sum_nonneg fun _ _ => cap_nn ..
  | succ q ih =>
    rw [pay]
    exact add_nonneg (by have := ih b;positivity)
      (div_nonneg (sum_nonneg fun _ _ => ih _) (by positivity))

def paid (W c n X A q b : ℕ) := ∑ d ∈ roughSet 2 X,
    ∑ a ∈ sites c n d, pay W (56*d) a A q b

theorem paid_zero (W c n X A b : ℕ) :
    paid W c n X A 0 b = ∑ i ∈ range A, poolCap c n X (b+i) W := by
  simp only [paid,pay,poolCap]
  rw [sum_comm (s:=range A)]
  exact sum_congr rfl fun d _ => sum_comm

theorem paid_succ (W c n X A q b : ℕ) :
    paid W c n X A (q+1) b = paid W c n X A q b / 2 +
     (∑ s ∈ range W, paid W c n X A q (b+s))/(4*W) := by
  simp only [paid,pay,sum_add_distrib,← sum_div]
  rw [sum_comm (s:=range W)]
  congr 2
  exact sum_congr rfl fun d _ => sum_comm

theorem paid_bound (hn : 40000000<n) (hs : shallow n (2*Majority.spanT n))
    (hx : X≤2*Majority.spanT n) (hw : grid n ≤ W) (ha : b+A+q*W≤height n) (c : ℕ) :
    paid W c n X A q b ≤ A*limit n*(3/4:ℝ)^q := by
  have hp : 0<W := (Wide.grid_pos n).trans hw
  induction q generalizing b with
  | zero =>
    rw [paid_zero,pow_zero,mul_one]
    apply (sum_le_sum (s:=range A) fun i hi => pool_bound (i:=b+i) hn hs hx
      (by have := mem_range.mp hi;omega) hw c).trans_eq
    simp
  | succ q ih =>
    rw [Nat.succ_mul] at ha
    rw [paid_succ]
    have h := sum_le_sum (s:=range W) fun s hs => ih (b:=b+s) (by have := mem_range.mp hs;omega)
    rw [sum_const,card_range,nsmul_eq_mul] at h
    apply (add_le_add (div_le_div_of_nonneg_right (ih (by omega)) (by norm_num))
      (div_le_div_of_nonneg_right h (by positivity))).trans_eq
    rw [pow_succ]
    field_simp
    <;> ring

end
end A262954.Window
