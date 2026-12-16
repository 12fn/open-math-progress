import Stationary
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

theorem primitive_total (hd : 0<d) (n : ℕ) :
    ∑ q ∈ d.divisors, primitive n q = ((blocked n d).card:ℤ) := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    rw [Nat.sum_divisors_prime_pow hp]
    induction k with
    | zero => simp [primitive]
    | succ k ih =>
      rw [sum_range_succ,ih (pow_pos hp.pos _),primitive_pow hp]
      ring
  | coprime a b ha hb hc h₁ h₂ =>
    have hp : 0<a := by omega
    have hq : 0<b := by omega
    rw [divisor_product hc,blocked_mul hp hq hc, Nat.cast_mul,← h₁ hp,← h₂ hq,sum_mul_sum]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      primitive_mul (Nat.Coprime.of_dvd (Nat.mem_divisors.mp hi).1 (Nat.mem_divisors.mp hj).1 hc) _

def stepB (n t : ℕ) := (Local.b n t:ℝ)

theorem step_mul (hc : x.Coprime y) (n : ℕ) :
    stepB n (x*y) = stepB n x * stepB n y := by rw [stepB,b_mul hc];simp [stepB]

theorem step_as (n q : ℕ) :
    stepB n q = kernelL q * (primitive n q:ℝ) := by
  unfold stepB Local.b kernelL char2
  split <;> push_cast <;> ring

theorem step_conv (hd : 0<d) (n : ℕ) :
    ∑ q ∈ d.divisors, stepB n q * kernelL (d/q) =
      kernelL d * (blocked n d).card := by
  have he (q) (hq : q∈d.divisors) : stepB n q * kernelL (d/q) =
      kernelL d * (primitive n q:ℝ) := by
    rw [step_as,mul_right_comm,← Arc.kernel_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1]
  rw [sum_congr rfl he,← mul_sum,← Int.cast_sum,primitive_total hd]
  simp

theorem cyl_conv (n D : ℕ) :
    cyl n D 1 0 1 = ∑ q ∈ Icc 1 D,stepB n q * series (D/q) := by
  have he := Arc.hyp_sum D (fun q k => stepB n q * kernelL k)
  simp_rw [← mul_sum] at he
  rw [cyl,show MainWeight.roughSet 2 D=(Icc 1 D).filter (fun d => d%2=1) by
    ext d; rw [Wide.odd_mem,mem_filter,mem_Icc];omega,sum_filter]
  unfold series
  rw [← he]
  refine sum_congr rfl fun d hd => ?_
  rw [step_conv (mem_Icc.mp hd).1,if_pos (one_dvd d)]
  unfold coeffAt kernelL char2
  split <;> ring

end
end A262954.Window
