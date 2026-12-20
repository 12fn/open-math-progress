import Symmetry
namespace Pent

def Good (u v : ℝ) := ∀ a b, Inside a → Inside b → Sep a b u v → sideLen a + sideLen b ≤ M

lemma flip {u v : ℝ} (h : Good (-u) v) : Good u v := by
  intro a b ha hb hs
  have e : Sep (reflect a) (reflect b) (-u) v := by
    unfold Sep
    rw [reflectF, reflectF, neg_neg]
    exact hs
  simpa only [reflectLen] using h _ _ (reflectIn ha) (reflectIn hb) e

lemma step {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : u ≠ 0 ∨ v ≠ 0)
    (rest : 0 < u-r*v → 0 < r*u+v → Good (u-r*v) (r*u+v)) : Good u v := by
  intro a b ha hb hs
  by_cases h : u ≤ p*v
  · have vp : 0 < v := by
      by_contra! h'
      have ve : v = 0 := le_antisymm h' hv
      rw [ve, mul_zero] at h
      exact hne.elim (fun x => x (le_antisymm h hu)) (fun x => x ve)
    exact wedge ha hb hu vp h hs
  have hu' : 0 < u := lt_of_le_of_lt (mul_nonneg p0 hv) (not_le.mp h)
  have hr := rp
  have vp : 0 < r*u+v := by positivity
  have next : Good (u-r*v) (r*u+v) := by
    rcases lt_or_ge 0 (u-r*v) with e|e
    · exact rest e vp
    apply flip
    have he := mir
    rw [GE] at he
    have w : -(u-r*v) ≤ p*(r*u+v) := by
      linarith only [congrArg (· * v) he,
        mul_le_mul_of_nonneg_left (not_le.mp h).le (show 0 ≤ 1+r*p by rw [← GE]; exact Gp.le)]
    exact fun _ _ hx hy sep => wedge hx hy (neg_nonneg.mpr e) vp w sep
  simpa only [turnLen, add_comm] using next _ _ (turnIn hb) (turnIn ha) (turnSep hs)

lemma quadrant {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : u ≠ 0 ∨ v ≠ 0) : Good u v := by
  apply step hu hv hne
  intro x y
  apply step x.le y.le (.inl x.ne')
  intro z w
  apply step z.le w.le (.inl z.ne')
  intro impossible _
  have r2 : 1-3*r^2 ≤ 0 := by nlinarith [rlo]
  have r3 : r^2-3 ≤ 0 := by nlinarith [rp,rhi]
  exfalso
  linarith only [impossible, mul_nonpos_of_nonpos_of_nonneg r2 hu,
    mul_nonpos_of_nonpos_of_nonneg r3 (mul_nonneg rp.le hv)]

lemma half {u v : ℝ} (hv : 0 ≤ v) (hne : u ≠ 0 ∨ v ≠ 0) : Good u v := by
  rcases le_total 0 u with hu|hu
  · exact quadrant hu hv hne
  apply flip
  exact quadrant (neg_nonneg.mpr hu) hv (hne.imp_left neg_ne_zero.mpr)

theorem upper {a b : Square} (h : Packed a b) : sideLen a + sideLen b ≤ M := by
  obtain ⟨ha,hb,u,v,hne,hs⟩ := h
  rcases le_total 0 v with hv|hv
  · exact half hv hne a b ha hb hs
  have e : Sep b a (-u) (-v) := by
    unfold Sep
    rw [neg_neg, neg_neg, add_comm]
    exact hs
  rw [add_comm]
  exact half (neg_nonneg.mpr hv) (hne.imp neg_ne_zero.mpr neg_ne_zero.mpr) b a hb ha e
end Pent
