import Shape
open Set
namespace Wedge.Params
noncomputable section
variable {p : Params} {e m w L : ℝ}

lemma Split.one (h : p.Split e m w) (hw : w ≤ 0) (hL : 0 < L) (hL' : L < 27) :
    (p.roots L).ncard = 1 := by
  have a := h.m1
  have b := h.mr
  have left := p.down le_rfl b.le (fun x hx =>
    h.neg hx.1.le (hw.trans_lt (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne))))
  have right := p.down a.le le_rfl (fun x hx =>
    h.neg (a.trans hx.1).le (hw.trans_lt (sq_pos_of_pos (sub_pos.mpr hx.1))))
  have l := piece L a.le (p.cont.mono (Icc_subset_Icc le_rfl b.le)) left
  have r := piece L b.le (p.cont.mono (Icc_subset_Icc a.le le_rfl)) right
  rw [p.restrict hL hL',(join a.le b.le l.1 r.1).2,l.2,r.2,p.Fone]
  have := p.Rend L hL
  split_ifs <;> first | rfl | (exfalso; grind)

def Folds (x y : ℝ) : Prop :=
  1 < x ∧ x < y ∧ y < p.R ∧ (∀ z, 1 ≤ z → (p.H z = 0 ↔ z = x ∨ z = y))

lemma Split.two (h : p.Split e m w) (hw : 0 < w) :
    ∃ x y, Folds (p := p) x y ∧ p.F x < p.F y ∧
    ∀ L, 0 < L → L < 27 → (p.roots L).ncard = test (p.F x) (p.F y) L := by
  have a := h.m1
  have b := h.mr
  have t := Real.sqrt_pos.mpr hw
  have t' := Real.sq_sqrt hw.le
  have xl : 1 < m - √w := by
    have g := h.endpoint le_rfl p.h1
    nlinarith
  have xy : m - √w < m + √w := by linarith
  have yr : m + √w < p.R := by
    have g := h.endpoint (a.trans b).le p.hR
    nlinarith
  have fac (z : ℝ) : p.H z = p.A*(z-e)*((z-(m-√w))*(m+√w-z)) := by
    rw [h.fac]
    have : w-(z-m)^2 = (z-(m-√w))*(m+√w-z) := by nlinarith
    rw [this]
  have pos (z : ℝ) (hz : 1 ≤ z) := mul_pos p.apos (sub_pos.mpr (h.e1.trans_le hz))
  have l := p.down le_rfl (xy.trans yr).le (by
    intro z hz
    rw [fac]
    exact mul_neg_of_pos_of_neg (pos z hz.1.le)
      (mul_neg_of_neg_of_pos (sub_neg.mpr hz.2) (sub_pos.mpr (hz.2.trans xy))))
  have mid := p.up xl.le yr.le (by
    intro z hz
    rw [fac]
    exact mul_pos (pos z (xl.trans hz.1).le) (mul_pos (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)))
  have r := p.down (xl.trans xy).le le_rfl (by
    intro z hz
    rw [fac]
    exact mul_neg_of_pos_of_neg (pos z ((xl.trans xy).trans hz.1).le)
      (mul_neg_of_pos_of_neg (sub_pos.mpr (xy.trans hz.1)) (sub_neg.mpr hz.1)))
  refine ⟨_,_,⟨xl,xy,yr,?_⟩,mid (left_mem_Icc.mpr xy.le) (right_mem_Icc.mpr xy.le) xy,?_⟩
  · intro z hz
    rw [fac,mul_eq_zero,or_iff_right (pos z hz).ne',mul_eq_zero,sub_eq_zero,sub_eq_zero,eq_comm (a := m+√w)]
  · intro L hL hL'
    rw [p.restrict hL hL']
    exact (count xl xy yr (p.Fone.symm ▸ hL' : L < p.F 1) (p.Rend L hL) p.cont l mid r).2

theorem classify (q : Params) :
    (0 < q.Δ → ∃ x y, Folds (p := q) x y ∧ q.F x < q.F y ∧
      ∀ L, 0 < L → L < 27 → (q.roots L).ncard = test (q.F x) (q.F y) L) ∧
    (q.Δ ≤ 0 → ∀ L, 0 < L → L < 27 → (q.roots L).ncard = 1) ∧
    (q.Δ = 0 → ∃ m ∈ Ioo 1 q.R, ∃ e ∈ Ioo 0 1, ∀ x, q.H x = -q.A*(x-e)*(x-m)^2) ∧
    (q.Δ < 0 → ∀ x, 1 ≤ x → q.H x < 0) := by
  obtain ⟨e,m,w,h⟩ := q.splitting
  rw [h.discr]
  refine ⟨fun hw => h.two (pos_of_mul_pos_right hw h.scale.le),
    fun hw _ => h.one (nonpos_of_mul_nonpos_right hw h.scale),?_,?_⟩
  · intro hw
    have z := (mul_eq_zero.mp hw).resolve_left h.scale.ne'
    refine ⟨m,⟨h.m1,h.mr⟩,e,⟨h.e0,h.e1⟩,fun x => ?_⟩
    rw [h.fac,z]
    ring
  · intro hw x hx
    exact h.neg hx ((neg_of_mul_neg_right hw h.scale.le).trans_le (sq_nonneg _))
end
end Wedge.Params
