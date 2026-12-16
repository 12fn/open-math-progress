import SideMask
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
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}

def phaseSum (c n W d i : ℕ) :=
   Wide.tone (fun p => band p W) c n d i + Wide.mean c n d

def headSum (c n W D i : ℕ) :=
  ∑ d ∈ roughSet 2 D, (phaseSum c n W d i).re

theorem headSum_eq (c n W D i : ℕ) :
    headSum c n W D i = BoxSum.block (fun d =>
      if Rough 2 d then (phaseSum c n W d i).re else 0) 0 D := by
  rw [BoxSum.block,← sum_filter,show Ioc 0 D=Icc 1 D by ext;simp;omega]
  rfl

def current (c n m W : ℕ) := Wide.kept c n (height n) (spanT n) m W

theorem as_headSum (hn : 40000000<n) (hi : i<height n) (c W m : ℕ) :
    (current c n m W i).re = ∑ d ∈ transition (spanT n), fall n m d i * headSum c n W d i := by
  simp_rw [headSum_eq,fall]
  rw [← Wide.drop_formula (span_big hn),BoxSum.block]
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,show Ioc 0 (2*spanT n) = Icc 1 (2*spanT n) by ext;simp;omega,
    current,Wide.kept,Wide.layer,Wide.avg,← sum_add_distrib,Complex.re_sum]
  apply sum_congr rfl
  intro d hd
  rw [chan,← mul_add,Wide.panel_eq (Wide.setup hn) hi (mem_rough.mp hd).1,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem fall_sum (hn : 40000000<n) (i m : ℕ) :
    ∑ d ∈ transition (spanT n), fall n m d i = 2 := by
  have ht := span_big hn
  unfold fall transition
  rw [sum_congr rfl (fun d hd => (Wide.paired ht (mem_Icc.mp hd).1 m (res n i)).symm)]
  rw [Wide.mass_identity (Majority.weight (spanT n) m (res n i)) (Wide.start_cut ht).2.2.le,
      Wide.weight_stop m _ _ (2*spanT n+1) (by omega),Majority.weight,if_pos (Wide.start_cut ht).1,sub_zero]

def mix (n W d : ℕ) (α β : ℝ) (i : ℕ) :=
  α*headSum 1 n W d i + β*headSum 2 n W d i

def blend (n m W r : ℕ) (α β : ℝ) (i : ℕ) :=
    (α:ℂ) * mask (Wide.square n r) (current 1 n m W) i +
    (β:ℂ) * mask (Wide.square n r) (current 2 n m W) i

theorem blend_eq (hn : 40000000<n) (hi : i<height n) (α β u : ℝ) (W m r : ℕ) :
    (blend n m W r α β i).re - 2*u*Wide.square n r i =
      ∑ d ∈ transition (spanT n),fall n m d i*(Wide.square n r i*(mix n W d α β i-u)) := by
  simp only [blend,mask,Complex.add_re,Complex.re_ofReal_mul,as_headSum hn hi,mix]
  rw [show 2*u*Wide.square n r i=(∑ d ∈ transition (spanT n),fall n m d i)*u*Wide.square n r i
    by rw [fall_sum hn]]
  simp only [mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end A262954.Window
