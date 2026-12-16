import Remove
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

open Majority (row weight pair)
theorem row_tau (ht : 0<T) (hl : 3*T^2 ≤ 4*R) (hu : R ≤ T^2) (hm : R%8=1)
    (c m : ℕ) :
    |row c T m R - sigma c R| ≤ LogBound.tau R * (3/4:ℝ)^m := by
  have hr : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hr.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hr.ne'
  have h : row c T m R = ∑ d ∈ R.divisors,weight T m R (R/d) * (chi c d:ℝ) := by
    symm
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    rw [Joint.complement_chi c hm (Nat.mem_divisors.mp hd).1]
  have ha (d) (hd : d ∈ R.divisors) :
      |weight T m R d * (chi c d:ℝ) + weight T m R (R/d) * (chi c d:ℝ) - 2*(chi c d:ℝ)| ≤
        2*(3/4:ℝ)^m := by
    rw [← add_mul,← sub_mul,abs_mul,show |(chi c d:ℝ)|=1 by unfold chi;split <;> norm_num,mul_one]
    have hdv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    simpa only [hdv] using pair (d:=d) (r:=R/d) ht (by rwa [hdv]) (by rwa [hdv]) m
  have hb := (abs_sum_le_sum_abs ..).trans (sum_le_sum ha)
  rw [sum_sub_distrib,sum_add_distrib,← h,← mul_sum,sum_const,nsmul_eq_mul,
    show (∑ d ∈ R.divisors,weight T m R d*(chi c d:ℝ))=row c T m R by rfl,
    show (∑ d ∈ R.divisors,(chi c d:ℝ))=sigma c R by rw [sigma,Int.cast_sum]] at hb

  unfold LogBound.tau
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb]

theorem mask_tau (g : Data n H T) (hr : uniqueAt n H r) (hf : f r=0)
    (hP : Poly 1 H j u f) (hc : c=1 ∨ c=2) (hi : i<H) (m : ℕ) :
    ‖mask f (signal c n T m) i‖ ≤ u*(LogBound.tau (res n i) * (3/4:ℝ)^m) := by
  have hu := hP.nn
  have hp : 0≤u*(LogBound.tau (res n i) * (3/4:ℝ)^m) := by unfold LogBound.tau;positivity
  by_cases he : i=r
  · rw [mask,he,hf,Complex.ofReal_zero,zero_mul,norm_zero]
    exact he ▸ hp
  rw [mask,Wide.signal]
  split
  · rename_i hh
    have hc' := hr i hi he c hc
    rw [present,if_pos hh] at hc'
    have hl : 3*T^2≤4*res n i := by
      have := Nat.pow_le_pow_left hi.le 4
      have := g.lower
      unfold res
      omega
    have hM : res n i ≤ 8*n+1 := by unfold res;omega
    have hv := row_tau g.pos hl (hM.trans g.upper) (by unfold res;omega) c m
    rw [hc',Int.cast_zero,sub_zero] at hv
    rw [_root_.norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (hP.le hi) hv (abs_nonneg _) hu
  · rwa [mul_zero,norm_zero]

theorem smear_total {F : ℕ → ℂ} (hw : 0<W) (ha : b+A+q*W≤H) :
    ‖smear W A q F b‖ ≤ ∑ i ∈ range H, ‖F i‖ := by
  induction q generalizing b with
  | zero =>
    rw [smear]
    apply (norm_sum_le ..).trans
    have he : Ico b (b+A) ⊆ range H := fun i hi =>
      mem_range.mpr (by have := (mem_Ico.mp hi).2;omega)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg he (f:=fun i => ‖F i‖)
      (fun i _ _ => norm_nonneg _))
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  | succ q ih =>
    rw [Nat.succ_mul] at ha
    rw [smear,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm]
    apply LowFreq.range_norm
    intro s hs
    exact ih (by omega)

theorem masked_total (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hr : uniqueAt n (height n) r) (hf : f r=0) (hP : Poly 1 (height n) j u f)
    (hc : c=1 ∨ c=2) (hw : 0<W) (ha : A+q*W≤height n) (m : ℕ) :
    ‖smear W A q (mask f (signal c n (spanT n) m)) 0‖ ≤
      u*(height n*limit n*(3/4:ℝ)^m) := by
  apply (smear_total hw (by omega : 0+A+q*W≤height n)).trans
  apply (sum_le_sum fun i hi => mask_tau (Wide.setup hn) hr hf hP hc (mem_range.mp hi) m).trans
  rw [← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_cost hn hs)
    (by positivity)) hP.nn

end
end A262954.Window
