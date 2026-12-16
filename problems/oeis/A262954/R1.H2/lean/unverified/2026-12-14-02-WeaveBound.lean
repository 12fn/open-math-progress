import Weave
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

variable {f : ℕ → ℝ}
theorem constant_poly (hf : Poly n H j u f) (hj : j=0) (x y : ℕ) : f x=f y := by
  induction hf with
  | single => simp [hj]
  | add _ _ h₁ h₂ => exact congrArg₂ (·+·) (h₁ hj) (h₂ hj)
  | up _ _ _ ih => exact ih (by omega)

theorem weave_nil (P W a A q k b : ℕ) : weave P W a A q k b (fun _ => 0) = 0 := by
  induction q generalizing b k with
  | zero => simp [weave_zero]
  | succ q ih => simp [weave_succ,ih]

def priceTag (r k : ℕ) := 128*((r:ℝ)+1)*(1/2:ℝ)^k

theorem priceTag_nn (r k : ℕ) : 0 ≤ priceTag r k := by unfold priceTag;positivity

theorem weave_bound (hf : Poly n H j u f) (hP : 0<P) (hw : 0<W)
    (hH : 0<H) (hj : 8*j*W≤H) (ha : A≤H) (hr : k+q≤r) (hq : j+3≤k+q) (a b : ℕ) :
    ‖weave P W a A q k b f‖ ≤ priceTag r k * u * P * pay W P a A q b := by
  induction q generalizing b j k u f with
  | zero =>
    rw [weave_zero,pay,mul_sum]
    apply (norm_sum_le ..).trans
    refine sum_le_sum fun i hi => ?_
    rw [_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hp : fee k ≤ priceTag r k := by
      unfold fee priceTag
      have : k≤r := by omega
      gcongr
    have hc := cap_nn W P (b+i) a
    apply (mul_le_mul (hf.le ((mem_range.mp hi).trans_le ha))
      (trail_bound hP hw (show 3≤k by omega) (b+i) a) (norm_nonneg _) hf.nn).trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_right hp hc) (Nat.cast_nonneg _)) hf.nn).trans_eq (by ring)

  | succ q ih =>
    have h₁ := ih (k:=k+1) hf hj (by omega) (by omega) b
    have h₂ := sum_le_sum (s:=range W)
      (f:=fun s => ‖weave P W a A q k (b+s) (fun i => f (s+i)-f i)‖)
      (g:=fun s => priceTag r k*(u/4)*P*pay W P a A q (b+s)) (by
        intro s hs
        rcases eq_or_ne j 0 with h|h
        · have he : (fun i => f (s+i)-f i) = fun _ => 0 := by
            funext i
            rw [constant_poly hf h _ i,sub_self]
          have := hf.nn
          have := pay_nn W P a A q (b+s)
          have := priceTag_nn r k
          rw [he,weave_nil,norm_zero];positivity
        exact ih (k:=k) (drop_poly hf hH (mem_range.mp hs).le hj)
          ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le j 1))).trans hj)
          (by omega) (by omega) (b+s))
    rw [← mul_sum] at h₂
    rw [weave_succ,pay]
    apply (norm_add_le ..).trans
    rw [norm_div,Complex.norm_natCast]
    apply (add_le_add h₁ (div_le_div_of_nonneg_right ((norm_sum_le ..).trans h₂)
      (Nat.cast_nonneg _))).trans_eq
    unfold priceTag
    rw [pow_succ]
    ring

end
end A262954.Window
