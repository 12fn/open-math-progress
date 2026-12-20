import Mathlib
namespace Pent
noncomputable section

def r : ℝ := √(5-2*√5)
def p : ℝ := (1-r^2)/(2*r)
def G : ℝ := (3-r^2)/2
def R : ℝ := 1/(2*r)
def D : ℝ := (r+p)*R
def T : ℝ := G*R
def M : ℝ := (2*(R+T)+r)/(2+r)

lemma rt : r^2 = 5-2*√5 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  exact Real.sq_sqrt (by nlinarith)
lemma poly : r^4-10*r^2+5 = 0 := by
  have e := congrArg (· ^ 2) (show (r^2 - 5) = -2*√5 by linarith [rt])
  linarith only [e, Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
lemma rdigits : 0.7265425280053608 < r ∧ r < 0.7265425280053610 := by
  have s5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have a : (2.23606797749978969:ℝ) < √5 := by
    nlinarith [Real.sqrt_nonneg (5:ℝ)]
  have b : √5 < (2.23606797749978970:ℝ) := by nlinarith
  have rr : 0 ≤ r := Real.sqrt_nonneg _
  constructor <;> nlinarith [rt]

lemma rlo : 72/100 ≤ r := by linarith [rdigits.1]
lemma rhi : r ≤ 73/100 := by linarith [rdigits.2]
lemma rp : 0 < r := by linarith [rlo]
lemma p0 : 0 ≤ p := by
  unfold p
  have h := rp
  exact div_nonneg (by nlinarith [rhi]) (by positivity)
lemma p1 : p ≤ 1/3 := by
  unfold p
  apply (div_le_iff₀ (by linarith [rp] : 0 < 2*r)).mpr
  nlinarith [rdigits.1]
lemma Gp : 0 < G := by unfold G; nlinarith [rhi, rp]
lemma Rr : 2*r*R = 1 := mul_div_cancel₀ _ (by linarith [rp] : 2*r ≠ 0)
lemma side : D = 1/2 + p*R := by unfold D; linarith [Rr]
lemma pEq : 2*r*p = 1-r^2 := mul_div_cancel₀ _ (by linarith [rp] : 2*r ≠ 0)
lemma GE : G = 1+r*p := by unfold G; linarith [pEq]
lemma G2 : G^2 = 1+r^2 := by unfold G; linarith [poly]
lemma mir : r-p = G*p := by
  have h := rp
  unfold G p
  field_simp
  linarith [poly]
lemma htEq : 2*r*(R+T) = 1+G := by
  unfold T
  linarith only [Rr, congrArg (· * G) Rr]
lemma ME : M*(2+r) = 2*(R+T)+r := div_mul_cancel₀ _ (by linarith [rp] : 2+r ≠ 0)
lemma digits : 1.39525645615498 < M ∧ M < 1.39525645615499 := by
  have he : (2*r*(2+r))*M = 5+r^2 := by
    have e := htEq
    unfold G at e
    linarith only [e, congrArg (· * r) ME]
  have h := rp
  have h' : 0 < 2*r*(2+r) := by positivity
  have el := mul_self_le_mul_self (by norm_num) rdigits.1.le
  have eu := mul_self_le_mul_self h.le rdigits.2.le
  constructor
  · apply lt_of_mul_lt_mul_left _ h'.le
    linarith only [he, eu, rdigits.2]
  · apply lt_of_mul_lt_mul_left _ h'.le
    linarith only [he, el, rdigits.1]
end
end Pent
