import Family
noncomputable section
namespace Randic
open Limb
variable {t s : ℝ}

/-- Count 1-2 edges. The argument p is 2 divided by the parent's degree. -/
def coupons : Limb → ℝ → ℝ
  | tip, p => if p = 1 then 1 else 0
  | line a, p => (if p = 2 then 1 else 0) + coupons a 1
  | fork a b, _ => coupons a (2/3) + coupons b (2/3)
  | fan a b c, _ => coupons a (1/2) + coupons b (1/2) + coupons c (1/2)

def fee (t : ℝ) := (U t-1)*(1-W t)

lemma discounted (ht : 0 < t) (h1 : t < 1) :
    A t - fee t < 0 ∧ B t - 2 * fee t < 0 := by
  obtain ⟨hv,hvw,hw,hu⟩ := weights ht
  have h := slope (x:=4/3) ht h1 (by norm_num) (by norm_num)
  have g := slope (x:=2/3) ht h1 (by norm_num) (by norm_num)
  have f := slope (x:=1/2) ht h1 (by norm_num) (by norm_num)
  have hu' : U t * W t = (4/3:ℝ)^t := by
    unfold U W
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [Real.rpow_one, ← hu'] at h
  rw [Real.rpow_one, ← show W t = (2/3:ℝ)^t from rfl] at g
  rw [Real.rpow_one, ← show V t = (1/2:ℝ)^t from rfl] at f
  have hv' : (1:ℝ)/2 < V t := by
    have := Real.rpow_lt_rpow_of_exponent_gt (show 0 < (1:ℝ)/2 by norm_num)
      (show (1:ℝ)/2 < 1 by norm_num) h1
    rwa [Real.rpow_one] at this
  unfold fee
  rw [A_eq, B_eq]
  constructor
  · linarith [mul_pos hv (sub_pos.mpr hw)]
  · linarith [mul_pos (sub_pos.mpr hv') (sub_pos.mpr (hvw.trans hw))]

/-- After taking a fee per coupon, both branch types lose strictly. -/
lemma need_coupons (ht : 0 < t) (h1 : t < 1) (z : Limb) (hz : branched z)
    (hwin : 0 ≤ X t z (U t)) : 2 < coupons z 2 := by
  obtain ⟨hv,hvw,hw,hu⟩ := weights ht
  obtain ⟨hA,hB⟩ := discounted ht h1
  have hf : 0 < fee t := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hw)
  have aux (a : Limb) (p : ℝ) (hp : p = 1 ∨ p = 2/3 ∨ p = 1/2 ∨ p = 2) :
      X t a (p^t) ≤ (coupons a p-1)*fee t ∧
      (branched a → X t a (p^t) < (coupons a p-1)*fee t) ∨ (a = tip ∧ p = 2) := by
    induction a generalizing p with
    | tip =>
      rcases hp with h|h|h|h
      · left; subst p; simp [X_tip,coupons,branched]
      · left; subst p
        norm_num [X_tip,coupons,branched,fee,W]
        linarith
      · left; subst p
        have e := mul_nonneg (sub_nonneg.mpr hvw.le) (sub_nonneg.mpr hu.le)
        unfold W V at e
        norm_num [X_tip,coupons,branched,fee,W]
        linarith
      · exact Or.inr ⟨rfl,h⟩
    | line a ia =>
      obtain ⟨ha,ha'⟩ := (ia 1 (by simp)).resolve_right (by norm_num)
      rw [Real.one_rpow] at ha ha'
      left
      rw [X_line,branched,coupons]
      split
      · constructor
        · linarith
        · intro; linarith
      · simpa using And.intro ha ha'
    | fork a b ia ib =>
      have ha := ((ia (2/3) (by simp)).resolve_right (by norm_num)).1
      have hb := ((ib (2/3) (by simp)).resolve_right (by norm_num)).1
      change X t a (W t) ≤ _ at ha
      change X t b (W t) ≤ _ at hb
      have hp' : V t ≤ p^t := by
        rcases hp with h|h|h|h <;> subst p
        · rw [Real.one_rpow]; exact (hvw.trans hw).le
        · exact hvw.le
        · exact le_rfl
        · exact (hvw.trans (hw.trans hu)).le
      left
      rw [X_fork,coupons]
      have e := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hw.le)
      constructor
      · linarith
      · intro; linarith
    | fan a b c ia ib ic =>
      have ha := ((ia (1/2) (by simp)).resolve_right (by norm_num)).1
      have hb := ((ib (1/2) (by simp)).resolve_right (by norm_num)).1
      have hc := ((ic (1/2) (by simp)).resolve_right (by norm_num)).1
      change X t a (V t) ≤ _ at ha
      change X t b (V t) ≤ _ at hb
      change X t c (V t) ≤ _ at hc
      have hp' : V t ≤ p^t := by
        rcases hp with h|h|h|h <;> subst p
        · rw [Real.one_rpow]; exact (hvw.trans hw).le
        · exact hvw.le
        · exact le_rfl
        · exact (hvw.trans (hw.trans hu)).le
      left
      rw [X_fan,coupons]
      have e := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr (hvw.trans hw).le)
      constructor
      · linarith
      · intro; linarith
  cases z with
  | tip => contradiction
  | line a =>
    obtain ⟨ha,ha'⟩ := (aux a 1 (by simp)).resolve_right (by norm_num)
    rw [Real.one_rpow] at ha'
    rw [X_line] at hwin
    rw [coupons, if_pos rfl]
    have hh := pos_of_mul_pos_left (hwin.trans_lt (ha' hz)) hf.le
    linarith
  | fork a b =>
    have ha := ((aux a (2/3) (by simp)).resolve_right (by norm_num)).1
    have hb := ((aux b (2/3) (by simp)).resolve_right (by norm_num)).1
    change X t a (W t) ≤ _ at ha
    change X t b (W t) ≤ _ at hb
    rw [X_fork] at hwin
    rw [coupons]
    apply lt_of_mul_lt_mul_right _ hf.le
    have e := mul_nonneg (sub_nonneg.mpr (hvw.trans hw).le) (sub_nonneg.mpr hw.le)
    unfold fee at *
    linarith
  | fan a b c =>
    have ha := ((aux a (1/2) (by simp)).resolve_right (by norm_num)).1
    have hb := ((aux b (1/2) (by simp)).resolve_right (by norm_num)).1
    have hc := ((aux c (1/2) (by simp)).resolve_right (by norm_num)).1
    change X t a (V t) ≤ _ at ha
    change X t b (V t) ≤ _ at hb
    change X t c (V t) ≤ _ at hc
    rw [X_fan] at hwin
    rw [coupons]
    apply lt_of_mul_lt_mul_right _ hf.le
    have e := mul_nonneg (sub_nonneg.mpr (hvw.trans hw).le) (sub_nonneg.mpr (hvw.trans hw).le)
    have e' := mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hvw.le)
    unfold fee at *
    linarith

end Randic
