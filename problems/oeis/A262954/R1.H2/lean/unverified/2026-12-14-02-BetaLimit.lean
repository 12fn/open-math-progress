import PoleLimit

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open Filter Topology
open ArithmeticFunction.vonMangoldt
variable [NeZero q] {a₀ : ZMod q}

def betaMass (q i j : ℕ) : ℝ :=
    (q.totient:ℝ)⁻¹ * (i.factorial:ℝ) * j.factorial / (i+j+1).factorial

theorem beta_pos (i j : ℕ) : 0<betaMass q i j := by
  have hh := Nat.totient_pos.mpr (NeZero.pos q)
  unfold betaMass
  positivity

theorem beta_zero (i : ℕ) :
    betaMass q i 0 = (q.totient:ℝ)⁻¹/(↑(i+1:ℕ)) := by
  rw [betaMass,add_zero,Nat.factorial_succ,Nat.factorial_zero,Nat.cast_mul,Nat.cast_one]
  field_simp

theorem beta_step (i j : ℕ) :
    betaMass q i (j+1) = betaMass q i j - betaMass q (i+1) j := by
  unfold betaMass
  rw [Nat.factorial_succ j,Nat.factorial_succ i,show i+1+j=i+j+1 by omega,
    ← add_assoc i j 1,Nat.factorial_succ (i+j+1)]
  push_cast
  field_simp
  <;> ring

theorem bead_sum (a₀ : ZMod q) (ht : 0<t) (i j : ℕ) : Summable (bead a₀ i j t) := by
  induction j generalizing i with
  | zero => rw [bead_zero]; exact pole_summable _ (lt_add_of_pos_right _ (by positivity))
  | succ j ih => rw [bead_step];exact (ih i).sub (ih (i+1))

theorem bead_lim (ha : IsUnit a₀) (i j : ℕ) :
    Tendsto (fun t => t * ∑' n,bead a₀ i j t n) (𝓝[>] 0) (𝓝 (betaMass q i j)) := by
  induction j generalizing i with
  | zero =>
    simp only [beta_zero,bead_zero]
    exact slope_lim ha (by positivity)
  | succ j ih =>
    rw [beta_step]
    apply ((ih i).sub (ih (i+1))).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0<t at ht
    rw [bead_step,(bead_sum a₀ ht i j).tsum_sub (bead_sum a₀ ht (i+1) j),mul_sub]

end
end A262954.LogMean

