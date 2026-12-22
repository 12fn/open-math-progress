import Rank
open Set
namespace Wedge
noncomputable section
open Params

theorem apex (q : Params) (d : q.Δ = 0) :
    ∃ m ∈ Ioo 4 q.R, 0 < q.F m ∧ q.F m < 27 ∧
    (∀ z, 1 ≤ z → (q.H z = 0 ↔ z = m)) ∧
    q.P (q.F m) m = 0 ∧ q.P1 (q.F m) m = 0 ∧
    q.P2 (q.F m) m = 0 ∧ q.P3 m ≠ 0 := by
  obtain ⟨m,⟨a,b⟩,e,⟨_,he⟩,h⟩ := (classify q).2.2.1 d
  have u (z : ℝ) (hz : 1 ≤ z) : q.H z = 0 ↔ z = m := by
    rw [h,mul_eq_zero,or_iff_right (mul_ne_zero (neg_ne_zero.mpr q.apos.ne')
      (sub_ne_zero.mpr (he.trans_le hz).ne')),sq_eq_zero_iff,sub_eq_zero]
  have hm := (u m a.le).mpr rfl
  have l := q.down le_rfl b.le (by
    intro z hz
    rw [h]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr q.apos)
      (sub_pos.mpr (he.trans hz.1))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz.2.ne)))
  have hi := l (left_mem_Icc.mpr a.le) (right_mem_Icc.mpr a.le) a
  rw [q.Fone] at hi
  have root : q.P (q.F m) m = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (q.vp a.le).ne')
  have o := q.order a.le root
  have j := q.collision a.le hm
  have hJ := j.1.mpr d
  exact ⟨m,⟨q.large a.le hm,b⟩,q.positive_level a hm,hi,u,root,
    o.1.mpr hm,(o.2.1 hm).mpr hJ,mt (o.2.2 hm hJ).mp (j.2 hJ)⟩

theorem wedges (k : ℝ) (hk : k = 1 ∨ k = 2) :
    ∃ t ∈ Ioo (lo k) (hi k), T k t = 0 ∧
    ∀ (s : ℝ) (hs : 0 < s) (ht : s < 1/20),
      let q := model k s hk hs ht
      (s < t → ∃ x y, q.Folds x y ∧ 0 < q.F x ∧ q.F x < 27 ∧ q.F x < q.F y ∧
        ∀ L, 0 < L → L < 27 → (q.roots L).ncard = test (q.F x) (q.F y) L) ∧
      (t ≤ s → ∀ L, 0 < L → L < 27 → (q.roots L).ncard = 1) ∧
      (s = t ↔ q.Δ = 0) ∧ (t < s → ∀ x, 1 ≤ x → q.H x < 0) := by
  obtain ⟨t,a,b,h⟩ := threshold k hk
  refine ⟨t,a,b,fun s hs ht => ?_⟩
  let q := model k s hk hs ht
  obtain ⟨h1,h2,h3⟩ := h s hs ht
  have c := classify q
  refine ⟨?_,fun v => c.2.1 (le_of_not_gt (mt h1.mp v.not_gt)),h2.symm,
    fun v => c.2.2.2 (h3.mpr v)⟩
  intro v
  obtain ⟨x,y,fold,ltF,ct⟩ := c.1 (h1.mpr v)
  obtain ⟨e,m,w,g⟩ := q.splitting
  have z := (fold.2.2.2 x fold.1.le).mpr (Or.inl rfl)
  have zz := (fold.2.2.2 y (fold.1.trans fold.2.1).le).mpr (Or.inr rfl)
  have eq (r : ℝ) (hr : 1 < r) (hr' : q.H r = 0) : w = (r-m)^2 := by
    rw [g.fac] at hr'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hr').resolve_left
      (mul_pos q.apos (sub_pos.mpr (g.e1.trans hr))).ne')
  have X := eq x fold.1 z
  have Y := eq y (fold.1.trans fold.2.1) zz
  have xm : x < m := by nlinarith [fold.2.1]
  have l := q.down le_rfl (fold.2.1.trans fold.2.2.1).le (by
    intro r hr
    apply g.neg hr.1.le
    nlinarith [hr.2])
  have hi := l (left_mem_Icc.mpr fold.1.le) (right_mem_Icc.mpr fold.1.le) fold.1
  rw [q.Fone] at hi
  exact ⟨x,y,fold,q.positive_level fold.1 z,hi,ltF,ct⟩

theorem coordinate (q : Params) (m : ℝ) (hm : 1 ≤ m) (h : q.H m = 0) (d : q.Δ = 0) :
    0 < q.B^2 + 3*q.A*q.C ∧
    m = (-9*q.A*q.D - q.B*q.C)/(2*(q.B^2 + 3*q.A*q.C)) := by
  have c := q.collision hm h
  have j := c.1.mpr d
  have e := sq_pos_of_ne_zero (c.2 j)
  unfold J at j
  unfold K at e
  unfold H at h
  have ic : q.C = 3*q.A*m^2-2*q.B*m := by linarith
  have id : q.D = q.A*m^3-q.B*m^2-q.C*m := by linarith
  have u : 0 < q.B^2 + 3*q.A*q.C := by rw [ic]; linarith
  refine ⟨u,(eq_div_iff (show 2*(q.B^2 + 3*q.A*q.C) ≠ 0 by positivity)).mpr ?_⟩
  rw [id,ic]
  ring

theorem paper (k s : ℝ) (hk : k = 1 ∨ k = 2) (hs : 0 < s) (ht : s < 1/20)
    (L r : ℝ) : 2*(model k s hk hs ht).P L (r-2) =
    2*k*s*r^4-2*(1+(2*k-1)*s)*r^3-2*L*(k*s-1)*r^2+
    2*L*((4*k-1)*s-4)*r-4*L*((2*k-1)*s-2) := by
  simp only [Params.P,Params.V,Params.N,model]
  ring

theorem regular {L r : ℝ} (hr : 2 < r) (hl : L < 27) :
    0 < r^3-L*(r-2) := by
  linarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr),
    mul_nonneg (sq_nonneg (r-3)) (show 0 ≤ r+6 by linarith)]

#print axioms paper
#print axioms regular
#print axioms coordinate
#print axioms wedges
#print axioms apex
#print axioms Params.rank
#print axioms Params.order
#print axioms Params.expansion
#print axioms Params.collision
end
end Wedge
