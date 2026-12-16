import Ltotal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma grid_budget {r : ℝ} (hr : 1 ≤ r) :
    Real.exp (10*r) * (Real.exp (4*r) *
      (2 * Real.exp (5*r) * Real.exp (-56*r) +
       Real.exp (31*r) * Real.exp (-56*r) * Real.exp (5*r) +
       Real.exp (5*r) * Real.exp (5*r)/Real.exp (31*r))) ≤ 1 := by
  have small {t : ℝ} (ht : t ≤ -3) : Real.exp t ≤ 1/4 := by
    have hh : 4 ≤ Real.exp (-t) :=
      (show 4 ≤ -t+1 by linarith).trans (Real.add_one_le_exp _)
    rw [one_div,← inv_inv (Real.exp t),← Real.exp_neg]
    exact one_div_le_one_div_of_le (by norm_num) hh |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le
  rw [mul_assoc 2]
  simp only [mul_add]
  rw [mul_left_comm _ 2, mul_left_comm (Real.exp (10*r)) 2]
  simp only [mul_add,← Real.exp_sub,← Real.exp_add]
  have h0 := small (t:=10*r+(4*r+(5*r+-56*r))) (by linarith)
  have hh := small (t:=10*r+(4*r+(31*r+-56*r+5*r))) (by linarith)
  have hh' := small (t:=10*r+(4*r+(5*r+5*r-31*r))) (by linarith)
  linarith

end OMA.A277312
