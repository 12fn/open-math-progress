import Ulist
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma width_quad : ∀ᶠ R : ℕ in atTop, (R:ℝ)^2 ≤ divWidth R := by
  filter_upwards [log_error (c:=1/10) (by norm_num) 0,eventually_ge_atTop 1]
    with R he hr
  rw [divWidth,← Real.log_le_iff_le_exp (by positivity),Real.log_pow,Nat.cast_ofNat]
  linarith [le_logScale R,log_nat_nonneg R]

lemma search_factor {R p : ℕ} (he : scale p = R) (hp : 0 < p)
    (hr : 20 ≤ R) (hx : 1 ≤ Real.log (sizeR R)) (hu : logScale R ≤ 5*R) :
    Real.log (2 * ((Nat.log 2 (2*p):ℝ) + peers R)) ≤ 6 + 5*R + (R:ℝ)^2/100 := by
  have hl : (Nat.log 2 (2*p):ℝ) ≤ 2 * Real.log (sizeR R) := by
    have h1 := Nat.pow_log_le_self 2 (by omega : 2*p ≠ 0)
    have h2 := scale_le p
    rw [he] at h2
    have h3 := Real.log_le_log (by positivity : (0:ℝ)<2^Nat.log 2 (2*p))
      (by exact_mod_cast h1.trans h2 : (2:ℝ)^Nat.log 2 (2*p) ≤ sizeR R)
    rw [Real.log_pow] at h3
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (2*p)),Real.log_two_gt_d9]
  have hP : (1:ℝ) ≤ peers R := by exact_mod_cast peers_pos R
  have hh : 2 * ((Nat.log 2 (2*p):ℝ) + peers R) ≤
      6 * Real.log (sizeR R) * peers R := by
    nlinarith [mul_le_mul_of_nonneg_left hP (show 0 ≤ Real.log (sizeR R) by linarith)]
  refine (Real.log_le_log (by positivity) hh).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)]
  unfold logScale at hu
  linarith only [hu,(log_peers hr).2,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
#print axioms search_factor
end OMA.A277312
