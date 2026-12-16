import RemoveGate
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

def coeffAt (n d : ℕ) (α β : ℝ) :=
  (α * chi 1 d + β * chi 2 d) * (blocked n d).card / d

def cyl (n D q : ℕ) (α β : ℝ) :=
  ∑ d ∈ roughSet 2 D, if q∣d then coeffAt n d α β else 0

def fieldSum (n D W i : ℕ) (α β : ℝ) :=
  ∑ q ∈ roughSet 2 D, (cyl n D q α β:ℂ) * Wide.simpleWaves n W q i

def totalAt (n D W i : ℕ) (α β : ℝ) :=
  cyl n D 1 α β + (fieldSum n D W i α β).re

theorem coeffAt_eq (n d : ℕ) (α β : ℝ) :
    coeffAt n d α β = factor α β d * Wide.coeff 2 n d := by
  rw [coeffAt,← factor_at,Wide.coeff]
  ring

theorem cyl_eq (n D q : ℕ) (α β : ℝ) :
    cyl n D q α β = α*Wide.multiples 1 n D q + β*Wide.multiples 2 n D q := by
  rw [cyl,Wide.multiples,Wide.multiples,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun d hd => by unfold coeffAt Wide.coeff; split <;> ring

theorem fieldSum_eq (hs : shallow n X) (hD : D≤X) (i W : ℕ) (α β : ℝ) :
    fieldSum n D W i α β = ∑ d ∈ roughSet 2 D,
    (factor α β d:ℂ)*Wide.tone (fun p => band p W) 2 n d i := by
  unfold fieldSum cyl
  simp only [Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨_,hl,ho⟩ := Wide.odd_mem.mp hd
  rw [Wide.tone_shape hs (hl.trans hD) ho,Wide.odd_divs hd,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [Wide.simple_shape (Wide.clear_two n) (Wide.odd_mem.mp hq).1]
  split
  · rw [coeffAt_eq,Complex.ofReal_mul,mul_assoc]
  simp

theorem totalAt_eq (hs : shallow n X) (hD : D≤X) (i W : ℕ) (α β : ℝ) :
    totalAt n D W i α β = ∑ d ∈ roughSet 2 D,
      factor α β d * (phaseSum 2 n W d i).re := by
  rw [totalAt,fieldSum_eq hs hD,cyl,Complex.re_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [if_pos (one_dvd _),coeffAt_eq,Complex.re_ofReal_mul,phaseSum,Complex.add_re,
    Wide.site_eq (Wide.odd_mem.mp hd).2.2,show Wide.share 2 n d=1 by simp [Wide.share]]
  unfold Wide.coeff;ring

theorem lit_fall (hn : 40000000<n) (hs : shallow n (2*spanT n)) (hi : i<height n)
    (m W : ℕ) (α β : ℝ) :
    (lit n m W i α β).re = ∑ d ∈ transition (spanT n),
      fall n m d i * totalAt n d W i α β := by
  let f := fun d => if Bilinear.Rough 2 d then factor α β d*(phaseSum 2 n W d i).re else 0
  have he (d) (hd : d ∈ transition (spanT n)) :
      totalAt n d W i α β = BoxSum.block f 0 d := by
    rw [totalAt_eq hs (mem_Icc.mp hd).2,BoxSum.block]
    unfold f
    rw [← sum_filter,show Ioc 0 d=Icc 1 d by ext;simp;omega]
    rfl
  rw [sum_congr rfl (fun d hd => congrArg (fun x => fall n m d i * x) (he d hd))]
  unfold fall
  rw [← Wide.drop_formula (span_big hn),BoxSum.block]
  unfold f
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,show Ioc 0 (2*spanT n)=Icc 1 (2*spanT n) by ext;simp;omega,
    lit,Complex.re_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Wide.panel_eq (Wide.setup hn) hi (mem_rough.mp hd).1]
  ring

end
end A262954.Window
