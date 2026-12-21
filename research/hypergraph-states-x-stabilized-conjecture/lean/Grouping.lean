import Angles
noncomputable section
namespace Nine
open Real
set_option maxHeartbeats 1200000

def summand (N : ℕ) (j : ℝ) :=
  Real.sign (cos (ang j)) * cos (π/4-ang j)^N / |cos (2*ang j)|

/-- Eq. (29) at r = 4, indexing the eight odd integers by 2i+1. -/
def lambda29 (N : ℕ) : ℝ :=
  2/16 * ∑ i ∈ Finset.range 8, summand N (2*(i:ℝ)+1)

private lemma pos_sign (j : ℝ) (hl : 0 < j) (hh : j < 8) :
    Real.sign (cos (ang j)) = 1 := by
  apply sign_of_pos
  apply cos_pos_of_mem_Ioo
  have hp := pi_pos
  unfold ang
  constructor <;> nlinarith

private lemma neg_sign (j : ℝ) (hl : 8 < j) (hh : j < 16) :
    Real.sign (cos (ang j)) = -1 := by
  apply sign_of_neg
  have hp := pi_pos
  apply cos_neg_of_pi_div_two_lt_of_lt <;> unfold ang <;> nlinarith

private lemma four (N : ℕ) (hn : Even N) (j : ℝ) (hl : 0 < j) (hh : j < 4) :
    2/16 * (summand N (4-j) + summand N (4+j) + summand N (12-j) + summand N (12+j)) =
      T j N 0 - T j 0 N := by
  have hs := spos hl (by linarith)
  have he (x : ℝ) : cos (π/2+x) = -sin x := by rw [cos_add, cos_pi_div_two,sin_pi_div_two]; ring
  unfold summand
  rw [pos_sign (4-j) (by linarith) (by linarith), pos_sign (4+j) (by linarith) (by linarith),
      neg_sign (12-j) (by linarith) (by linarith), neg_sign (12+j) (by linarith) (by linarith)]
  rw [show π/4-ang (4-j) = ang j by unfold ang; ring,
      show π/4-ang (4+j) = -ang j by unfold ang; ring,
      show π/4-ang (12-j) = -(π/2-ang j) by unfold ang; ring,
      show π/4-ang (12+j) = -(π/2+ang j) by unfold ang; ring,
      show 2*ang (4-j) = π/2-2*ang j by unfold ang; ring,
      show 2*ang (4+j) = π/2+2*ang j by unfold ang; ring,
      show 2*ang (12-j) = (π/2-2*ang j)+π by unfold ang; ring,
      show 2*ang (12+j) = (π/2+2*ang j)+π by unfold ang; ring]
  simp only [cos_neg, cos_add_pi, cos_pi_div_two_sub, he, abs_neg, abs_of_pos hs, hn.neg_pow,T,w]
  ring

theorem grouping (N : ℕ) (hn : Even N) : lambda29 N = lam N := by
  have h := congrArg₂ (· + ·) (four N hn 1 (by norm_num) (by norm_num))
    (four N hn 3 (by norm_num) (by norm_num))
  unfold lambda29 lam
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]
end Nine
