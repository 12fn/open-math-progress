import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Set
noncomputable section
namespace BernoulliBarrier

/- The inverse barrier has equation A r² = (1 - L r) v with L = 1/F.
We use the polynomial form. The next state has vNext = v + r + a. -/
def B (A L r v : ℝ) : ℝ := A * (r*r) - (1-L*r)*v

lemma threshold {A L v r x : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hv : 0 ≤ v) (hr : 0 ≤ r)
    (h : 0 ≤ B A L r v) (ht : A * x^2 ≤ (1-L*x)*v) : x ≤ r := by
  by_contra! hn
  have h1 := mul_lt_mul_of_pos_left (show r^2 < x^2 by nlinarith) hA
  have h2 := mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hn.le hL.le) (1:ℝ)) hv
  unfold B at h
  linarith

lemma jump {A L v r a q w : ℝ}
    (hA : 0 < A) (hL : 0 < L) (ha : 0 < a) (hr : 0 ≤ r)
    (hw : 0 < w) (he : w = 1-L*r) (hc : (4*A - 2*L)*a = 1)
    (hq : 0 < q) (hqe : q*(A*(1+w)) = w^2)
    (hb : A*r^2 ≤ w*v) :
    A * (r+q)^2 ≤ (1-L*(r+q))*(v+r+a) := by
  have hw1 : w ≤ 1 := by nlinarith
  have hd : w ≤ (A*(1+w)^2 - L*w*(1+w))*a := by
    have h := mul_le_mul_of_nonneg_right
      (show (4*A-2*L)*w ≤ A*(1+w)^2-L*w*(1+w) by
        nlinarith only [mul_nonneg hA.le (sq_nonneg (1-w)),
          mul_nonneg (mul_nonneg hL.le hw.le) (sub_nonneg.mpr hw1)]) ha.le
    nlinarith only [h, congrArg (fun x => x*w) hc]
  have hrem : q ≤ a*(w-L*q)*(1+w) := by
    apply le_of_mul_le_mul_right _ (show 0 < A*(1+w) by positivity)
    linear_combination w * hd + (1+a*L*(1+w)) * hqe
  have hnew : 0 ≤ w-L*q := by
    by_contra! hn
    have hp := mul_neg_of_pos_of_neg ha hn
    nlinarith only [hrem, hq, mul_neg_of_neg_of_pos hp (show 0 < 1+w by positivity)]
  have hid : (1+w)*(w*A*(r+q)^2-(w-L*q)*(A*r^2+w*r)) = w*q := by
    linear_combination (w*q + r*(1+w)) * hqe +
      (A*q*r*(1+w) + w*q*(1+w)) * he
  rw [show (1-L*(r+q)) = w-L*q by rw [he]; ring]
  apply le_of_mul_le_mul_left _ (show 0 < (1+w)*w by positivity)
  linear_combination hid + w * hrem + (1+w)*(w-L*q) * hb

/-- Sign of the derivative of B on a hypothetical negative component.
Here R is the preceding state's slope, p = dF/ds for reversed time s. -/
lemma derivative {A L v r a R p dA : ℝ}
    (hA : 0 < A) (hL : 0 < L) (ha : 0 < a) (hr : 0 ≤ r)
    (hv : 0 ≤ v) (hR : 0 ≤ R) (hp : 0 ≤ p)
    (hc : (4*A - 2*L)*a = 1) (hdA : -p*A*L ≤ dA)
    (prev : 0 ≤ B A L R (v+r+a)) (bad : B A L r v < 0) :
    0 ≤ dA*(r*r)+A*((R+p-r)*r+r*(R+p-r)) -
      (-(-p*L^2*r + L*(R+p-r))*v + (1-L*r)*r) := by
  let w := 1-L*r
  have hb : A*r^2 ≤ w*v := by unfold B at bad; unfold w; linarith
  have hw : 0 < w := by
    by_contra! hn
    change A*(r*r) - w*v < 0 at bad
    linarith only [bad, mul_nonneg hA.le (mul_self_nonneg r),
      mul_nonpos_of_nonpos_of_nonneg hn hv]
  let q := w^2/(A*(1+w))
  have hq : 0 < q := by unfold q; positivity
  have he : q*(A*(1+w)) = w^2 := div_mul_cancel₀ _ (by positivity)
  have hR' := threshold hA hL (by positivity) hR prev
    (jump hA hL ha hr hw rfl hc hq he hb)
  have hq' : w*r ≤ (2*A*r+L*v)*q := by
    apply le_of_mul_le_mul_left _ hw
    have hw' : w = 1-L*r := rfl
    linear_combination L*q*hb - r*he - A*r*q*hw'
  have hp' : 0 ≤ dA*(r*r) + p*(2*A*r+L*v) - p*L^2*r*v := by
    have hw' : w = 1-L*r := rfl
    have aux : 0 ≤ p*A*r + p*w*(A*r+L*v) := by positivity
    linear_combination r^2 * hdA + p*(A*r+L*v)*hw' + aux
  unfold w at hq'
  linear_combination hq' + (2*A*r+L*v)*hR' + hp'

lemma nonnegative {f : ℝ → ℝ} {t : ℝ}
    (cont : ContinuousOn f (Icc 0 t)) (init : 0 ≤ f 0)
    (step : ∀ s ∈ Ioo 0 t, f s < 0 → ∃ d, HasDerivAt f d s ∧ 0 ≤ d) :
    ∀ s ∈ Icc 0 t, 0 ≤ f s := by
  intro s hs
  by_contra! hn
  have con := cont.mono (show Icc 0 s ⊆ Icc 0 t from Icc_subset_Icc_right hs.2)
  have hc := isCompact_Icc.of_isClosed_subset
    (con.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0:ℝ))))
    inter_subset_left
  obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn
    (show (Icc 0 s ∩ f ⁻¹' Ici 0).Nonempty from ⟨0, ⟨le_rfl, hs.1⟩, init⟩)
    continuousOn_id
  have mono : MonotoneOn f (Icc z s) := by
    have derivs : ∀ x ∈ interior (Icc z s), ∃ d, HasDerivAt f d x ∧ 0 ≤ d := by
      rw [interior_Icc]
      intro x hx
      apply step x ⟨lt_of_le_of_lt hz.1.1 hx.1, hx.2.trans_le hs.2⟩
      by_contra! hx'
      exact (not_le.mpr hx.1) (@hm x ⟨⟨hz.1.1.trans hx.1.le, hx.2.le⟩, hx'⟩)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (con.mono (Icc_subset_Icc_left hz.1.1))
    · intro x hx
      obtain ⟨d,h,_⟩ := derivs x hx
      exact h.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d,h,h'⟩ := derivs x hx
      rwa [h.deriv]
  exact (not_le.mpr hn) ((show 0 ≤ f z from hz.2).trans
    (mono (left_mem_Icc.mpr hz.1.2) (right_mem_Icc.mpr hz.1.2) hz.1.2))

/-- A continuation segment in reversed time. r = R_m, R = R_{m-1}.
The identity between successive v's is included in prev. -/
theorem segment {t : ℝ} {A L r v a R p dA : ℝ → ℝ}
    (conA : ContinuousOn A (Icc 0 t)) (conL : ContinuousOn L (Icc 0 t))
    (conr : ContinuousOn r (Icc 0 t)) (conv : ContinuousOn v (Icc 0 t))
    (v0 : v 0 = 0) (r0 : r 0 = 0)
    (positive : ∀ x ∈ Ioo 0 t, 0 < A x ∧ 0 < L x ∧ 0 < a x ∧ 0 ≤ r x ∧
      0 ≤ v x ∧ 0 ≤ R x ∧ 0 ≤ p x)
    (coef : ∀ x ∈ Ioo 0 t, (4*A x-2*L x)*a x = 1 ∧ -p x*A x*L x ≤ dA x)
    (diff : ∀ x ∈ Ioo 0 t, HasDerivAt A (dA x) x ∧
      HasDerivAt L (-p x*(L x)^2) x ∧ HasDerivAt r (R x+p x-r x) x ∧
      HasDerivAt v (r x) x)
    (prev : ∀ x ∈ Ioo 0 t, 0 ≤ B (A x) (L x) (R x) (v x+r x+a x)) :
    ∀ x ∈ Icc 0 t, 0 ≤ B (A x) (L x) (r x) (v x) := by
  apply nonnegative (f := fun x => B (A x) (L x) (r x) (v x))
  · exact (conA.mul (conr.mul conr)).sub
      ((continuousOn_const.sub (conL.mul conr)).mul conv)
  · simp [B,v0,r0]
  intro x hx hbad
  obtain ⟨ha,hl,hr,hv⟩ := diff x hx
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := positive x hx
  exact ⟨_, (ha.mul (hr.mul hr)).sub (((hl.mul hr).const_sub 1).mul hv),
    derivative h1 h2 h3 h4 h5 h6 h7 (coef x hx).1 (coef x hx).2 (prev x hx) hbad⟩

#print axioms segment

/-- The chord inequality for (17). x₀ and x₁ correspond to
2λ - a + v at the two endpoints. -/
lemma chord {A L v₀ v₁ x₀ x₁ s : ℝ}
    (hA : 0 < A) (hL : 0 < L) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (lo : A*x₀^2 ≤ (1-L*x₀)*v₀) (hi : A*x₁^2 ≤ (1-L*x₁)*v₁)
    (dv : v₀ ≤ v₁) (dx : x₀ ≤ x₁) :
    A*((1-s)*x₀+s*x₁)^2 ≤ (1-L*((1-s)*x₀+s*x₁))*((1-s)*v₀+s*v₁) := by
  have h : 0 ≤ s*(1-s)*(A*(x₁-x₀)^2 + L*(x₁-x₀)*(v₁-v₀)) :=
    mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs'))
      (add_nonneg (by positivity)
        (mul_nonneg (mul_nonneg hL.le (sub_nonneg.mpr dx)) (sub_nonneg.mpr dv)))
  linear_combination (1-s)*lo + s*hi + h

lemma endpoint_sign {A L a v r u l : ℝ}
    (hA : 0 < A) (hL : 0 < L) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hu : u ≤ v) (ha : v < a) (h : 0 ≤ B A L r v)
    (lo : A*(2*l-a+u)^2 ≤ (1-L*(2*l-a+u))*u)
    (hi : A*(2*l)^2 ≤ (1-L*(2*l))*a) :
    2*l ≤ a-v+r := by
  let s := (v-u)/(a-u)
  have dau : 0 < a-u := by linarith
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hu) dau.le
  have hs' : s ≤ 1 := (div_le_iff₀ dau).mpr (by linarith)
  have eq : s*(a-u) = v-u := div_mul_cancel₀ _ dau.ne'
  have ht := chord hA hL hs hs' lo hi (by linarith) (by linarith)
  rw [show (1-s)*(2*l-a+u)+s*(2*l) = 2*l-a+v by linarith,
    show (1-s)*u+s*a = v by linarith] at ht
  linarith [threshold hA hL hv hr h ht]

/-- The positive-part squared estimate at the end of §7. -/
lemma stop_square (p z : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    p*(z^2+p-1) ≤ (max (z+p-1) 0)^2 := by
  rcases le_total (z+p-1) 0 with h|h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonpos_of_nonneg_of_nonpos hp (by nlinarith)
  rw [max_eq_left h]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg (1-z))]

/-- V is the value one state lower. U and V include the time and bonus
updates. The derivative data come from (9)-(10), (15) and (17). -/
structure Trial (U V : ℝ → ℝ) (l : ℝ) : Prop where
  lpos : 0 ≤ l
  conU : ContinuousOn U (Icc 0 1)
  conV : ContinuousOn V (Icc 0 1)
  data : ∀ p ∈ Ioo (0:ℝ) 1, U 0 < (1-p)*U p+p*V p →
    ∃ f r R h H d : ℝ,
      HasDerivAt U (f-r+2*l*p*h) p ∧ HasDerivAt V (f-R+2*l*p*H) p ∧
      H ≤ h ∧ U p - V p = f-r+max d 0 ∧
      ((d ≤ 0 ∧ 2*l*h ≤ R-r) ∨ (0 ≤ d ∧ r = 0 ∧ h = 1 ∧ 2*l ≤ d+R))

theorem trial_bound {U V : ℝ → ℝ} {l : ℝ} (t : Trial U V l)
    {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : (1-p)*U p+p*V p ≤ U 0 := by
  apply sub_nonneg.mp
  apply nonnegative (f := fun x => U 0 - ((1-x)*U x+x*V x)) _ _ _ p hp
  · exact continuousOn_const.sub (((continuousOn_const.sub continuousOn_id).mul
      t.conU).add (continuousOn_id.mul t.conV))
  · simp
  intro x hx hbad
  obtain ⟨f,r,R,h,H,d,hU,hV,hH,e,sg⟩ := t.data x hx (by linarith)
  refine ⟨_, ((((hasDerivAt_id' x).const_sub 1).mul hU).add
    ((hasDerivAt_id' x).mul hV)).const_sub _, ?_⟩
  have hpos := t.lpos
  have hx' := hx.1.le
  rcases sg with ⟨hd, hs⟩|⟨hd, hr,hh,hs⟩
  · rw [max_eq_right hd] at e
    linear_combination 2*l*x^2*hH + x*hs - e
  · rw [max_eq_left hd] at e
    subst h; subst r
    have ht : 0 ≤ (1-x)*d := mul_nonneg (by linarith [hx.2]) hd
    linear_combination 2*l*x^2*hH + x*hs + ht - e

#print axioms endpoint_sign
#print axioms stop_square
#print axioms trial_bound

/-- On a fixed rank interval, subdivide at all offer prices and at the
promotion boundary. μ is length, z is the promotion indicator, c is any
separating value of the cost U - V. -/
theorem rank_interval {ι : Type} (s : Finset ι) (μ z : ι → ℝ)
    (U V : ι → ℝ → ℝ) (l p c : ℝ) (hp : p ∈ Icc (0:ℝ) 1)
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (mass : ∑ i ∈ s, μ i * z i = p * ∑ i ∈ s, μ i)
    (sort : ∀ i ∈ s, (z i = 1 ∧ c ≤ U i p - V i p) ∨
      (z i = 0 ∧ U i p - V i p ≤ c))
    (bounds : ∀ i ∈ s, Trial (U i) (V i) l) :
    ∑ i ∈ s, μ i * ((1-z i)*U i p + z i*V i p) ≤ ∑ i ∈ s, μ i * U i 0 := by
  have hh : ∑ i ∈ s, μ i * ((1-z i)*U i p + z i*V i p) ≤
      ∑ i ∈ s, (μ i * U i 0 + ((p * μ i) - μ i * z i)*c) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := trial_bound (bounds i hi) hp
    have hc : 0 ≤ (z i-p)*(U i p-V i p-c) := by
      rcases sort i hi with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1]; exact mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h2)
      rw [h1]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hp.1]) (by linarith)
    have h' := hμ i hi
    linear_combination μ i * h + μ i * hc
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mass, sub_self, zero_mul, add_zero] at hh
  exact hh

#print axioms rank_interval
end BernoulliBarrier
