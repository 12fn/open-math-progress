import Tree

noncomputable section
namespace Randic
open Limb
variable {t r : ℝ}

/-- L is the only positive allowance, for a parent of degree four. -/
lemma allowance (hr : Root r) (ht : 0 < t) (hle : t ≤ r) :
    ∃ L : ℝ, 0 ≤ L ∧ A t ≤ L ∧ B t + 2*L ≤ 0 ∧ L < (W t - V t)*(1-W t) := by
  obtain ⟨hb,hc⟩ := BC_neg ht (hle.trans_lt hr.hi)
  have hf : F t ≤ 0 := by
    rcases hle.eq_or_lt with h|h
    · rw [h, hr.zero]
    · exact (hr.left ht h).le
  obtain ⟨_,hvw,hw,_⟩ := weights ht
  rcases le_total (A t) 0 with h|h
  · exact ⟨0, le_rfl, h, by linarith, mul_pos (sub_pos.mpr hvw) (sub_pos.mpr hw)⟩
  · refine ⟨A t,h,le_rfl,by linarith [F_eq t],?_⟩
    rw [C_eq] at hc
    rw [A_eq]
    linarith

theorem upper (hr : Root r) (ht : 0 < t) (hle : t ≤ r) (a : Limb) (ha : branched a) :
    X t a (U t) < 0 := by
  obtain ⟨L,hL,hA,hB,hgap⟩ := allowance hr ht hle
  obtain ⟨_,hvw,hw,hu⟩ := weights ht
  have aux (z : Limb) : X t z (V t) ≤ L ∧ X t z (W t) ≤ 0 ∧ X t z 1 ≤ 0 ∧
      (branched z → ∀ p, W t ≤ p → X t z p < 0) := by
    induction z with
    | tip =>
      simp only [X_tip, branched, false_implies, and_true, sub_self, zero_mul, le_refl]
      exact ⟨(mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hL,
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)⟩
    | line a ia =>
      simp only [X_line, branched]
      exact ⟨ia.2.2.1.trans hL, ia.2.2.1, ia.2.2.1, fun h _ _ => ia.2.2.2 h 1 hw.le⟩
    | fork a b ia ib =>
      have h (p : ℝ) (hp : W t ≤ p) : X t (fork a b) p < 0 := by
        rw [X_fork]
        linarith only [hA, hgap, ia.2.1, ib.2.1,
          mul_le_mul_of_nonneg_right (sub_le_sub_left hp (V t)) (sub_nonneg.mpr hw.le)]
      refine ⟨?_,(h _ le_rfl).le,(h 1 hw.le).le,fun _ => h⟩
      rw [X_fork]
      linarith only [hA, ia.2.1, ib.2.1]
    | fan a b c ia ib ic =>
      have h (p : ℝ) (hp : W t ≤ p) : X t (fan a b c) p < 0 := by
        rw [X_fan]
        have hh := mul_le_mul (sub_le_sub_right hp (V t)) (sub_le_sub_left hvw.le 1)
          (sub_nonneg.mpr hw.le) (sub_nonneg.mpr (hvw.le.trans hp))
        linarith only [hB, hgap, ia.1, ib.1, ic.1, hh]
      refine ⟨?_,(h _ le_rfl).le,(h 1 hw.le).le,fun _ => h⟩
      rw [X_fan]
      linarith only [hB, ia.1, ib.1, ic.1]
  exact (aux a).2.2.2 ha _ (hw.trans hu).le

end Randic
