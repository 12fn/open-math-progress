import Model
open Set
namespace Wedge.Params
noncomputable section
variable (p : Params)

lemma apos : 0 < p.A :=
  mul_pos (mul_pos (by norm_num) p.hb) (by linarith [p.hb'])

lemma bbound : 3*p.A < p.B ∧ p.B < 2 := by
  unfold A B
  constructor <;> nlinarith [p.hs,p.hs',p.hb,p.hb',sq_nonneg p.b]

lemma h1 : p.H 1 < 0 := by
  have : p.H 1 = -3*(1-p.s-p.b) := by unfold H A B C D; ring
  rw [this]
  linarith [p.hs',p.hb']

lemma hR : p.H p.R < 0 := by
  have hp : 0 < p.R := div_pos (by norm_num) p.hb
  have hr : 1 < p.R := by rw [R,lt_div_iff₀ p.hb]; linarith [p.hb']
  have ar : p.A*p.R = 4*(1-p.b) := by have := p.hb; unfold A R; field_simp; ring
  have h : p.B - p.A*p.R < 0 := by linarith [p.bbound.2,p.hb']
  have c : p.C + p.D < 0 := by unfold C D; nlinarith [p.hs',p.hb']
  have d : 0 < p.D := by unfold D; exact mul_pos (by linarith [p.hs']) p.hs
  have h' : p.C*p.R+p.D < 0 := by nlinarith
  unfold H
  linarith [mul_neg_of_neg_of_pos h (sq_pos_of_pos hp)]

lemma early : ∃ e ∈ Ioo (0:ℝ) 1, p.H e = 0 := by
  have q : 0 < p.H 0 := by
    simp only [H,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
    unfold D
    exact mul_pos (by linarith [p.hs']) p.hs
  have hc : Continuous p.H := by unfold H; fun_prop
  obtain ⟨e,he,he'⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨p.h1.le,q.le⟩)
  refine ⟨e,⟨he.1.lt_of_ne ?_,he.2.lt_of_ne ?_⟩,he'⟩
  · rintro rfl; linarith
  · rintro rfl; linarith [p.h1]

structure Split (e m w : ℝ) : Prop where
  e0 : 0 < e
  e1 : e < 1
  m1 : 1 < m
  mr : m < p.R
  fac : ∀ x, p.H x = p.A*(x-e)*(w-(x-m)^2)
  discr : p.Δ = 4*p.A^4*((e-m)^2-w)^2*w

lemma splitting : ∃ e m w, p.Split e m w := by
  obtain ⟨e,⟨e0,e1⟩,he⟩ := p.early
  have a := p.apos
  let m := (p.B/p.A-e)/2
  let w := p.C/p.A + m^2 + 2*m*e
  have ib : p.B = p.A*(2*m+e) := by unfold m; field_simp; ring
  have ic : p.C = p.A*(w-m^2-2*m*e) := by unfold w; field_simp; ring
  have id : p.D = p.A*e*(m^2-w) := by
    rw [H,ib,ic] at he
    linarith
  have m1 : 1 < m := by
    have : 3 < p.B/p.A := (lt_div_iff₀ a).mpr p.bbound.1
    unfold m
    linarith
  have mr : m < p.R := by
    have ar : p.A*p.R = 4*(1-p.b) := by have := p.hb; unfold A R; field_simp; ring
    apply lt_of_mul_lt_mul_left _ a.le
    nlinarith [p.bbound.2,p.hb']
  refine ⟨e,m,w,e0,e1,m1,mr,?_,?_⟩
  · intro x
    rw [H,ib,ic,id]
    ring
  · rw [Δ,ib,ic,id]
    ring

variable {p} {e m w : ℝ}

lemma Split.neg (h : p.Split e m w) {x : ℝ} (hx : 1 ≤ x) (hx' : w < (x-m)^2) :
    p.H x < 0 := by
  rw [h.fac]
  exact mul_neg_of_pos_of_neg (mul_pos p.apos (sub_pos.mpr (h.e1.trans_le hx))) (sub_neg.mpr hx')

lemma Split.endpoint (h : p.Split e m w) {x : ℝ} (hx : 1 ≤ x) (hh : p.H x < 0) :
    w < (x-m)^2 := by
  rw [h.fac] at hh
  exact sub_neg.mp (neg_of_mul_neg_right hh (mul_pos p.apos (sub_pos.mpr (h.e1.trans_le hx))).le)

lemma Split.scale (h : p.Split e m w) : 0 < 4*p.A^4*((e-m)^2-w)^2 := by
  have g := h.endpoint le_rfl p.h1
  have v : 0 < (e-m)^2-w := by nlinarith [h.e1,h.m1]
  have := p.apos
  positivity

end
end Wedge.Params
