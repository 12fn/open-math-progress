import Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Bounds for inverse length and the mean value formula for the inverse cube. -/
namespace Half
noncomputable section

lemma prodB {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma minusB {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a-b| ≤ A+B := (abs_sub ..).trans (add_le_add ha hb)

lemma plusB {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a+b| ≤ A+B := (abs_add_le ..).trans (add_le_add ha hb)

lemma powerB {a b M E : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (he : |a-b| ≤ E) (n : ℕ) :
    |a^n-b^n| ≤ E*n*M^(n-1) := by
  apply (abs_pow_sub_pow_le ..).trans
  have := max_le ha hb
  have : 0 ≤ E := (abs_nonneg _).trans he
  gcongr

def rt (s : ℝ) := (Real.sqrt s)⁻¹

lemma rtBounds {s w e : ℝ} (hs : 1 ≤ 4*s) (hw : 0 < w) (he : |s*w^2-1| ≤ e) :
    |rt s| ≤ 2 ∧ |rt s - w| ≤ 2*e := by
  have sp : 0 < s := by linarith
  have tp : 0 < rt s := inv_pos.mpr (Real.sqrt_pos.mpr sp)
  have eq : rt s ^ 2 * s = 1 := by
    rw [rt, inv_pow, Real.sq_sqrt sp.le, inv_mul_cancel₀ sp.ne']
  have small : |rt s| ≤ 2 := by
    rw [abs_of_pos tp]
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (rt s))]
  refine ⟨small, ?_⟩
  have key : |rt s - w| * (rt s + w) = |rt s| * |rt s| * |s*w^2-1| := by
    rw [← abs_of_pos (add_pos tp hw), ← abs_mul, ← abs_mul, ← abs_mul]
    rw [show (rt s - w) * (rt s + w) = -(rt s * rt s * (s*w^2-1)) by
          linear_combination w^2 * eq, abs_neg]
  have k := mul_le_mul small he (abs_nonneg _) (by norm_num)
  rw [abs_of_pos tp] at key k
  apply le_of_mul_le_mul_left _ tp
  nlinarith [mul_le_mul_of_nonneg_left k tp.le, mul_nonneg hw.le (abs_nonneg (rt s-w))]

lemma derivRt (s : ℝ) (h : 0 < s) :
    HasDerivAt (fun v => rt v ^ 3) (-(3/2)*rt s ^ 5) s := by
  have q := Real.sqrt_pos.mpr h
  have hd := ((Real.hasDerivAt_sqrt h.ne').inv q.ne').pow 3
  change HasDerivAt (fun v => rt v ^ 3) _ s at hd
  refine (show -(3/2)*rt s ^ 5 = _ from ?_).symm ▸ hd
  simp [rt]
  ring

lemma meanLt {s t : ℝ} (hs : 0 < s) (h : s < t) :
    ∃ q ∈ Set.Icc s t, rt t ^ 3 - rt s ^ 3 = (-(3/2)*rt q ^ 5)*(t-s) := by
  obtain ⟨q,hq,he⟩ := exists_hasDerivAt_eq_slope (fun v => rt v ^ 3)
    (fun v => -(3/2)*rt v ^ 5) h
    (fun a ha => (derivRt a (hs.trans_le ha.1)).continuousAt.continuousWithinAt)
    (fun a ha => derivRt a (hs.trans ha.1))
  exact ⟨q,Set.Ioo_subset_Icc_self hq, ((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

lemma mean {s t c : ℝ} (hc : 1 ≤ 2*c)
    (hs : |s-c| ≤ 1/10^18) (ht : |t-c| ≤ 1/10^18) :
    ∃ q : ℝ, |q-c| ≤ 1/10^18 ∧
      rt s ^ 3 - rt t ^ 3 = (-(3/2)*rt q ^ 5)*(s-t) := by
  rw [abs_le] at hs ht
  rcases lt_trichotomy s t with h|h|h
  · obtain ⟨q,⟨u,v⟩,e⟩ := meanLt (by linarith) h
    refine ⟨q,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    linarith
  · exact ⟨s,abs_le.mpr hs, by rw [h]; ring⟩
  · obtain ⟨q,⟨u,v⟩,e⟩ := meanLt (by linarith) h
    exact ⟨q,abs_le.mpr ⟨by linarith,by linarith⟩,e⟩

lemma rtPowers {c w s : ℝ} (hw : 0 < w) (hl : w ≤ 2)
    (hc : 1 ≤ 2*c) (he : |c*w^2-1| ≤ eps) (hs : |s-c| ≤ 1/10^18) :
    |rt s ^ 3 - w^3| ≤ 1/10^15 ∧ |rt s ^ 5 - w^5| ≤ 1/10^15 := by
  have w2 : |w| ≤ 2 := by rwa [abs_of_pos hw]
  have ss : 1 ≤ 4*s := by linarith [(abs_le.mp hs).1]
  have err : |s*w^2-1| ≤ 5/10^18 := by
    rw [show s*w^2-1 = (s-c)*(w*w) + (c*w^2-1) by ring]
    apply (plusB (prodB hs (prodB w2 w2)) he).trans
    norm_num [eps]
  obtain ⟨h1,h2⟩ := rtBounds ss hw err
  exact ⟨(powerB h1 w2 h2 3).trans (by norm_num), (powerB h1 w2 h2 5).trans (by norm_num)⟩

end
end Half
