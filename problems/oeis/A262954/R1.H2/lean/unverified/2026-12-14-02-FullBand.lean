import BasicCost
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

def actual (n m i : ℕ) (α β : ℝ) : ℂ :=
  (↑(α*row 1 (spanT n) m (res n i) + β*row 2 (spanT n) m (res n i)):ℂ)

theorem oriented.actual_le (hv : oriented α β) (hn : 40000000<n) (hi : i<height n) (m : ℕ) :
    ‖actual n m i α β‖ ≤ |norms n i α β| + 2*(LogBound.tau (res n i)*(3/4:ℝ)^m) := by
  have g := Wide.setup hn
  have hl : 3*(spanT n)^2≤4*res n i := by
    have := Nat.pow_le_pow_left hi.le 4
    have := g.lower
    unfold res;omega
  have hm : res n i ≤ (spanT n)^2 := by have := g.upper;unfold res;omega
  have he (c : ℕ) := row_tau g.pos hl hm (by unfold res;omega) c m
  unfold actual norms
  rw [Complex.norm_real,Real.norm_eq_abs]
  rw [← sub_le_iff_le_add']
  apply (abs_sub_abs_le_abs_sub ..).trans
  rw [add_sub_add_comm,← mul_sub,← mul_sub,two_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hv.1).trans (he 1))
    ((mul_le_of_le_one_left (abs_nonneg _) hv.2).trans (he 2))

theorem oriented.actual_total (hv : oriented α β) (hn : 40000000<n)
    (hs : shallow n (2*spanT n)) (hw : 0<W) (ha : A+q*W≤height n) (m : ℕ) :
    ‖smear W A q (fun i => actual n m i α β) 0‖ ≤
      budget n + 2*(height n * limit n * (3/4:ℝ)^m) := by
  apply (smear_total hw (by omega : 0+A+q*W≤height n)).trans
  apply (sum_le_sum fun i hi => hv.actual_le hn (mem_range.mp hi) m).trans
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  exact add_le_add (hv.all_norms hn) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (div_cost hn hs) (by positivity)) (by positivity))

def dark (n m W i : ℕ) (α β : ℝ) :=
    ∑ d ∈ roughSet 2 (2*spanT n),
      (factor α β d:ℂ)*chan (highBand W) 2 n (height n) (spanT n) m d i

def lit (n m W i : ℕ) (α β : ℝ) :=
    ∑ d ∈ roughSet 2 (2*spanT n),
      (factor α β d:ℂ)*((panel n (height n) (spanT n) m d i:ℂ)*phaseSum 2 n W d i)

theorem full_split (hn : 40000000<n) (hi : i<height n) (m W : ℕ) (α β : ℝ) :
    actual n m i α β = lit n m W i α β + dark n m W i α β := by
  have h := (Wide.setup hn).lt hi
  have ho : res n i%8=1 := by unfold res;omega
  unfold actual lit dark
  rw [Majority.weight_filter ho,Majority.weight_filter ho]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (Wide.odd_mem.mp hd).1
  rw [chan,phaseSum,← mul_add,← mul_add,add_right_comm,Wide.panel_eq (Wide.setup hn) hi hd']
  have he : Wide.tone (fun p => band p W) 2 n d i + Wide.tone (highBand W) 2 n d i =
      Wide.tone nonzero 2 n d i := by
    rw [Wide.tone,Wide.tone,Wide.tone,← mul_add,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun a _ => by
      rw [add_comm,highBand,sum_sdiff (show band (56*d) W ⊆ nonzero (56*d) from filter_subset ..)]
  rw [he,Wide.tone_eq hd' h]
  have hh := congrArg Complex.ofReal (factor_at α β d)
  push_cast at hh
  simp only [Wide.safe,true_or,true_and]
  split <;> simp only [Complex.ofReal_zero,Complex.ofReal_intCast] 
  · linear_combination -(↑(Majority.weight (spanT n) m (res n i) d):ℂ) * hh
  ring

end
end A262954.Window
