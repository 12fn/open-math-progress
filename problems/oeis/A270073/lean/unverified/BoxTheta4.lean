import BoxPrime4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

open Real
variable {s : Finset ℕ}
lemma theta (h : ∀ q ∈ s, Nat.Prime q ∧ q≤N) :
    ∑ q ∈ s, log q ≤ 3*(N:ℝ)/2 := by
  have hs : s ⊆ (Icc 0 N).filter Nat.Prime := by
    intro q hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(h q hq).2⟩,(h q hq).1⟩
  have he := Chebyshev.theta_le_log4_mul_x (x:=(N:ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast] at he
  have hl : log 4 ≤ 3/2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith [log_two_lt_d9]
  apply (sum_le_sum_of_subset_of_nonneg hs ?_).trans
  · linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) N)]
  intro q hq _
  exact log_nonneg (by exact_mod_cast (mem_filter.mp hq).2.pos)

def fringe (q : ℕ) := (3*q).sqrt+1
noncomputable def cost (q : ℕ) := (fringe q:ℝ)*log q/q

lemma fringe_lim (hq : Nat.Prime q) : fringe q^2≤9*q := by
  unfold fringe
  have h : (3*q).sqrt^2≤3*q := Nat.le_sqrt'.mp le_rfl
  nlinarith [hq.two_le,sq_nonneg ((3*q).sqrt:ℤ)]

lemma cost_lim (hq : Nat.Prime q) (h : (N/2)^2<q) : (N:ℝ)*cost q≤9*log q := by
  have hh : N^2≤9*q := by
    have he : N≤2*(N/2)+1 := by omega
    by_cases hv : N/2=0
    · have : N≤1 := by omega
      nlinarith [hq.two_le]
    nlinarith [Nat.pow_le_pow_left (show N≤3*(N/2) by omega) 2]
  have hu : N*fringe q≤9*q := by nlinarith [Nat.mul_le_mul hh (fringe_lim hq)]
  have he : (N:ℝ)*fringe q≤9*q := by exact_mod_cast hu
  have hl : 0≤log q := log_nonneg (by exact_mod_cast hq.pos)
  have hp := hq.pos
  rw [cost,← mul_div_assoc,div_le_iff₀ (by positivity : 0<(q:ℝ))]
  linarith [mul_le_mul_of_nonneg_right he hl]


end FourSquareRefinement.Boxes
