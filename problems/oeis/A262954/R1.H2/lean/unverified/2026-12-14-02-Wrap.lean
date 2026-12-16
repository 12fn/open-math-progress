import WeaveBound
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

theorem weave_as (P W a A q : ℕ) (f : ℕ → ℝ) :
    weave P W a A q 0 0 f = smear W A q (fun i => (f i:ℂ)*
      ∑ h ∈ highBand W P, e (((i:ℝ)-a)*(h/(P:ℝ)))) 0 := by
  simp only [weave,bundle,pow_zero,one_mul,Nat.cast_zero,zero_sub,mul_sum,smear_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← smear_mul]
  congr 2
  funext i
  rw [Majority.wave,sub_eq_neg_add,add_mul,e_add,mul_left_comm]

theorem wrap_eq (c n H T d m W A q : ℕ) (f : ℕ → ℝ) :
    smear W A q (mask f (chan (highBand W) c n H T m d)) 0 =
    (chi c d:ℂ)/(56*d:ℕ) * ∑ a ∈ sites c n d,
      weave (56*d) W a A q 0 0 (fun i => f i*panel n H T m d i) := by
  simp_rw [weave_as,← smear_sum]
  rw [← smear_mul]
  congr 2
  funext i
  rw [mask,chan,Wide.tone,← mul_sum,Complex.ofReal_mul]
  ring

theorem wrap_bound (g : Data n H T) (hf : Poly 1 H j u f) (hw : 0<W) (hd : 0<d)
    (hH : 0<H) (hj : 8*(j+4*N m)*W ≤ H) (ha : A≤H) (hq : j+4*N m+3≤q) (c : ℕ) :
    ‖smear W A q (mask f (chan (highBand W) c n H T m d)) 0‖ ≤
      priceTag q 0 * (u*Majority.price m) * ∑ a ∈ sites c n d, pay W (56*d) a A q 0 := by
  have hb : ‖(chi c d:ℂ)‖ = 1 := by unfold chi;split <;> norm_num
  rw [wrap_eq,_root_.norm_mul,norm_div,hb,Complex.norm_natCast,one_div,
    inv_mul_le_iff₀ (by positivity),mul_sum,mul_sum]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun a _ => ?_
  apply (weave_bound (k:=0) (q:=q) (r:=q) (hf.mul (Wide.poly_panel g d m))
    (by positivity : 0<56*d) hw hH hj ha (by omega) (by omega) a 0).trans_eq
  ring

end
end A262954.Window
