import Threshold
open Set
namespace Wedge.Params
noncomputable section
variable (p : Params)

def J (x : ℝ) := -3*p.A*x^2 + 2*p.B*x+p.C
def K (x : ℝ) := -6*p.A*x+2*p.B
def P1 (L x : ℝ) := L*(2*(1-p.b)*x-p.s)-3*(x+2)^2*(1-p.s-p.b*x)+p.b*(x+2)^3
def P2 (L x : ℝ) := L*(1-p.b)-3*(x+2)*(1-p.s-p.b*x)+3*p.b*(x+2)^2
def P3 (x : ℝ) := -(1-p.s-p.b*x)+3*p.b*(x+2)

lemma expansion (x L t : ℝ) : p.P L (x+t) =
    p.P L x+p.P1 L x*t+p.P2 L x*t^2+p.P3 x*t^3+p.b*t^4 := by
  unfold P P1 P2 P3 V N
  ring

lemma positive_level {x : ℝ} (hx : 1 < x) (he : p.H x = 0) : 0 < p.F x := by
  have E : 2*(x-1)*(1-p.s-p.b*x)*((1-p.b)*x-p.s) = (x+2)*x*(1-p.s-p.b) := by
    unfold H A B C D at he
    linarith
  have x0 : 0 < x := by linarith
  have v : 0 < (1-p.b)*x-p.s := by nlinarith [p.hb',p.hs']
  have a : 0 < 1-p.s-p.b := by linarith [p.hb',p.hs']
  have g : 0 < 2*(x-1)*(1-p.s-p.b*x)*((1-p.b)*x-p.s) := by rw [E]; positivity
  have t := pos_of_mul_pos_right (pos_of_mul_pos_left g v.le) (show 0 ≤ 2*(x-1) by linarith)
  exact div_pos (mul_pos (by positivity) t) (p.vp hx.le)

lemma identities (L x : ℝ) :
    p.V x * p.P1 L x - (2*(1-p.b)*x-p.s)*p.P L x = -(x+2)^2*p.H x ∧
    2*p.V x * p.P2 L x - 2*(1-p.b)*p.P L x = -2*(x+2)*p.H x-(x+2)^2*p.J x ∧
    6*p.V x * p.P3 x + 2*(2*(1-p.b)*x-p.s)*p.P2 L x - 2*(1-p.b)*p.P1 L x =
      -2*p.H x - 4*(x+2)*p.J x - (x+2)^2*p.K x := by
  unfold P P1 P2 P3 N V J K H A B C D
  constructor
  · ring
  constructor <;> ring

lemma order {x L : ℝ} (hx : 1 ≤ x) (hf : p.P L x = 0) :
    (p.P1 L x = 0 ↔ p.H x = 0) ∧
    (p.H x = 0 → (p.P2 L x = 0 ↔ p.J x = 0)) ∧
    (p.H x = 0 → p.J x = 0 → (p.P3 x = 0 ↔ p.K x = 0)) := by
  obtain ⟨h,i,j⟩ := p.identities L x
  have v := (p.vp hx).ne'
  have a : x+2 ≠ 0 := by linarith
  have hh : p.P1 L x = 0 ↔ p.H x = 0 := by
    have e := congrArg (fun z => z = 0) h
    simpa [hf,mul_eq_zero,v,a] using e
  refine ⟨hh,?_⟩
  have ii (H : p.H x = 0) : p.P2 L x = 0 ↔ p.J x = 0 := by
    have e := congrArg (fun z => z = 0) i
    simpa [hf,H,mul_eq_zero,v,a] using e
  refine ⟨ii,fun H G => ?_⟩
  have e := congrArg (fun z => z = 0) j
  simpa [H,G,hh.mpr H,(ii H).mpr G,mul_eq_zero,v,a] using e

lemma collision {x : ℝ} (hx : 1 ≤ x) (he : p.H x = 0) :
    (p.J x = 0 ↔ p.Δ = 0) ∧ (p.J x = 0 → p.K x ≠ 0) := by
  obtain ⟨e,m,w,h⟩ := p.splitting
  have a := p.apos
  have u := sub_pos.mpr (h.e1.trans_le hx)
  have g : w-(x-m)^2 = 0 := (mul_eq_zero.mp ((h.fac x).symm.trans he)).resolve_left
    (mul_pos a u).ne'
  have i : p.J x = -2*p.A*(x-e)*(x-m) := by
    have l := h.fac (x-1)
    have r := h.fac (x+1)
    unfold J
    unfold H at l r
    linarith [congrArg (fun z => p.A*z) g]
  have j : p.K x = -2*p.A*(x-e)-4*p.A*(x-m) := by
    have l := h.fac (x-1)
    have r := h.fac (x+1)
    have c := h.fac x
    unfold K
    unfold H at l r c
    linarith
  have t : p.J x = 0 ↔ x = m := by rw [i,mul_eq_zero, or_iff_right (by
    exact mul_ne_zero (mul_ne_zero (by norm_num) a.ne') u.ne'),sub_eq_zero]
  rw [t,h.discr,mul_eq_zero,or_iff_right h.scale.ne',sub_eq_zero.mp g,sq_eq_zero_iff,sub_eq_zero]
  refine ⟨Iff.rfl,?_⟩
  intro eq
  rw [j,← eq,sub_self,mul_zero,sub_zero]
  exact mul_ne_zero (mul_ne_zero (by norm_num) a.ne') u.ne'
end
end Wedge.Params
