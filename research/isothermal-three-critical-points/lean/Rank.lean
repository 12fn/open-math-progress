import Multiplicity

namespace Wedge.Params
noncomputable section
variable (p : Params)

lemma large {x : ℝ} (hx : 1 ≤ x) (h : p.H x = 0) : 4 < x := by
  by_contra! he
  have x0 : 0 < x := by linarith
  have b := p.hb
  have s := p.hs
  have a : 0 < 1-p.s := by linarith [p.hs']
  have c : 0 < 1-p.b := by linarith [p.hb']
  have hh : p.H x = (1-p.s)*(1-p.b)*x*(x-4) +
      p.b*x^2*(3*p.s-2*(1-p.b)*(x-1))-2*(1-p.s)*p.s*(x-1) := by
    unfold H A B C D
    ring
  have g := mul_nonneg (show 0 ≤ 2*(1-p.s)*p.s by positivity) (sub_nonneg.mpr hx)
  rcases le_or_gt 2 x with v|v
  · have u : 3*p.s-2*(1-p.b)*(x-1) < 0 := by nlinarith [p.hs',p.hb']
    linarith [mul_neg_of_pos_of_neg (show 0 < p.b*x^2 by positivity) u,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1-p.s)*(1-p.b)*x by positivity) (sub_nonpos.mpr he)]
  · have u : 3*p.s-2*(1-p.b)*(x-1) < 1 := by nlinarith [p.hs']
    have j : (1-p.s)*(1-p.b) > 1/2 := by nlinarith [p.hs',p.hb']
    have k : (1-p.s)*(1-p.b)*(x-4) + p.b*x < 0 := by
      nlinarith [p.hb',mul_pos (sub_pos.mpr j) (show 0 < 4-x by linarith)]
    linarith [mul_neg_of_pos_of_neg x0 k,mul_lt_mul_of_pos_left u (show 0 < p.b*x^2 by positivity)]

def Ps (k L x : ℝ) := (1+k*x)*((x+2)^3-L*x)
def P1s (k L x : ℝ) := k*((x+2)^3-L*x)+(1+k*x)*(3*(x+2)^2-L)
def Vl (x : ℝ) := 2*(1-p.b)*x-p.s
def Hs (k x : ℝ) := -2*k*(1-2*p.b)*x^3 +
  ((-1+2*k)*(1-p.b)-k*(1-p.s+2*p.b)+3*k*p.s+3*p.b)*x^2 +
  (2*(p.s+2*(1-p.b))-2*(1-p.s)*(1-2*k))*x+2-4*p.s

lemma slope {k x : ℝ} (hk : k = 1 ∨ k = 2) (hb : p.b = k*p.s) (hx : 4 < x) :
    p.Hs k x < 0 := by
  have x0 : 0 < x := by linarith
  have h := p.hs'
  have l := p.hs
  have e : 0 < x^3 - 4*x^2 := by linarith [mul_pos (sq_pos_of_pos x0) (sub_pos.mpr hx)]
  have f : 4*x < x^2 := by nlinarith
  have b := mul_lt_mul_of_pos_right h (pow_pos x0 3)
  have c := mul_pos l x0
  have d := mul_lt_mul_of_pos_right h (pow_pos x0 2)
  unfold Hs
  rw [hb]
  rcases hk with rfl|rfl <;> linarith

theorem rank {k L x : ℝ} (hk : k = 1 ∨ k = 2) (hb : p.b = k*p.s)
    (hx : 1 ≤ x) (hf : p.P L x = 0) (hg : p.P1 L x = 0) :
    0 < p.V x * P1s k L x - p.Vl x * Ps k L x := by
  have h := (p.order hx hf).1.mp hg
  have v := p.slope hk hb (p.large hx h)
  have id : p.V x * P1s k L x - p.Vl x * Ps k L x =
    -(x+2)^2*p.Hs k x + x*(1+k*x)*p.P1 L x - (1+2*k*x)*p.P L x := by
    unfold V Vl P1s Ps Hs P1 P N
    unfold V
    rw [hb]
    ring
  rw [id,hf,hg,mul_zero,mul_zero,add_zero,sub_zero]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos (by linarith) _)) v
end
end Wedge.Params
