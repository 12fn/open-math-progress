import PivotMinBase5
namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c D : ℤ}

lemma negative (h : 0<b^2-a*c) (hb : 2*|b|≤|a|) (hc : |a|≤|c|) : a*c<0 := by
  by_contra! he
  have hl : |a|^2≤a*c := by
    rw [← abs_of_nonneg he,abs_mul,sq]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have ht := pow_le_pow_left₀ (by positivity) hb 2
  nlinarith only [hl,h,ht,sq_abs b,sq_nonneg b]

lemma gap (h : 0<b^2-a*c) (hb : 2*|b|≤|a|) (hc : |a|≤|c|)
    (hp : |a|≤|a+c+2*b|) (hn : |a|≤|a+c-2*b|) :
    4*(b^2-a*c)=5*a^2 ∨ 2*a^2≤b^2-a*c := by
  have ht := negative h hb hc
  have hh : |a| * |c|= -(a*c) := by rw [← abs_mul,abs_of_neg ht]
  rcases le_or_gt (2*|a|) |c| with hl|hl
  · right
    nlinarith only [mul_le_mul_of_nonneg_left hl (abs_nonneg a),hh,sq_abs a,sq_nonneg b]
  have he : |a|=|c| ∧ 2*|b|=|a| := by
    have := mul_neg_iff.mp ht
    simp only [abs_eq_max_neg] at hb hc hp hn hl ⊢
    omega
  left
  rw [← he.1] at hh
  have h₁ := congrArg (fun x : ℤ => x^2) he.2
  nlinarith only [h₁,hh,sq_abs a,sq_abs b]

end FourSquareRefinement.PivotMin
