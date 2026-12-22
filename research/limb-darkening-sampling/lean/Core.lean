import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

noncomputable section
namespace Sing
def q (a b c x : ℝ) := a - 2*b*x + c*x^2
def cost (a b c : ℝ) := a - 4*b/3 + c/2
def L (v : ℝ) := v^2 - 4*v/3 + 1/2
def Phys (a b c : ℝ) := 0 < b ∧ cost a b c < 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < q a b c x
def AG (a b c : ℝ) := cost a b c < 1 ∧ 0 < q a b c 1 ∧ 0 < a ∧
  0 < cost a b c ∧ 0 < b ∧ 0 < c ∧ b^2 < a*c

variable {a b c : ℝ}

theorem Lpos (v : ℝ) : 0 < L v := by
  unfold L
  nlinarith [sq_nonneg (v-2/3)]

theorem endpoint (hb : 0 < b) (hc : c ≤ b) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < q a b c x) ↔ 0 < q a b c 1 := by
  refine ⟨fun h => h 1 (by norm_num) le_rfl, ?_⟩
  intro h x hx hx'
  have h1 : 0 ≤ 2*b-c*(1+x) := by nlinarith
  unfold q at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hx') h1]

theorem vertex (hc : 0 < c) (x : ℝ) :
    q a b c x = a - b^2/c + c*(x-b/c)^2 := by
  unfold q
  field_simp
  ring

theorem interior (hb : 0 < b) (h : b < c) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < q a b c x) ↔ b^2 < a*c := by
  have hc := hb.trans h
  have eq : 0 < a - b^2/c ↔ b^2 < a*c := by rw [sub_pos, div_lt_iff₀ hc]
  constructor
  · intro hp
    have hv := hp (b/c) (div_pos hb hc).le (by rw [div_le_iff₀ hc, one_mul]; exact h.le)
    rw [vertex hc, sub_self, zero_pow (by decide), mul_zero, add_zero] at hv
    exact eq.mp hv
  · intro hg x _ _
    rw [vertex hc]
    exact add_pos_of_pos_of_nonneg (eq.mpr hg) (by positivity)

theorem ag_iff : AG a b c ↔ cost a b c < 1 ∧ 0 < b ∧ 0 < c ∧ b^2 < a*c := by
  constructor
  · rintro ⟨h,_,_,_,hb,hc,hg⟩
    exact ⟨h,hb,hc,hg⟩
  rintro ⟨h,hb,hc,hg⟩
  have hm : 0 < a - b^2/c := by rwa [sub_pos, div_lt_iff₀ hc]
  refine ⟨h,?_,?_,?_,hb,hc,hg⟩
  · rw [vertex hc]
    exact add_pos_of_pos_of_nonneg hm (by positivity)
  · linarith [div_pos (sq_pos_of_pos hb) hc]
  · have he : cost a b c = a - b^2/c + c * L (b/c) := by
      unfold cost L
      field_simp
      ring
    rw [he]
    exact add_pos hm (mul_pos hc (Lpos _))

theorem ag_phys (h : AG a b c) : Phys a b c := by
  obtain ⟨hs,hb,hc,hg⟩ := ag_iff.mp h
  refine ⟨hb,hs,fun x _ _ => ?_⟩
  have hm : 0 < a - b^2/c := by rwa [sub_pos, div_lt_iff₀ hc]
  rw [vertex hc]
  exact add_pos_of_pos_of_nonneg hm (by positivity)

open Real Filter MeasureTheory Set
open scoped Topology

-- Use an unscaled parameter in the tangent substitution.
def H (t : ℝ) := t / (1+t^2) + arctan t

theorem Hderiv (t : ℝ) : HasDerivAt H (2 / (1+t^2)^2) t := by
  have hp : 0 < 1+t^2 := by positivity
  convert! (((hasDerivAt_id' t).div (((hasDerivAt_id' t).pow 2).const_add 1) hp.ne').add
    (hasDerivAt_arctan t)) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

def J (v : ℝ) := (√18)^3 / 2 * H (√18 * (v-2/3))

theorem Jderiv (v : ℝ) : HasDerivAt J (1 / L v ^ 2) v := by
  have hs : (√18)^2 = 18 := sq_sqrt (by norm_num)
  have he : 1 + (√18 * (v-2/3))^2 = 18 * L v := by
    rw [mul_pow,hs]
    unfold L
    ring
  convert! ((Hderiv _).comp v (((hasDerivAt_id' v).sub_const (2/3)).const_mul (√18))).const_mul
    ((√18)^3/2) using 1
  rw [he]
  have hp := Lpos v
  field_simp
  ring_nf
  all_goals nlinarith [congrArg (fun x : ℝ => x^2) hs]

theorem Jmono : StrictMono J := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(Jderiv x).deriv]
  have := Lpos x
  positivity

theorem unique_inverse (y : ℝ) (hy : y ∈ Icc (J 0) (J 1)) :
    ∃! v : ℝ, v ∈ Icc 0 1 ∧ J v = y := by
  have h : Continuous J := continuous_iff_continuousAt.mpr (fun v => (Jderiv v).continuousAt)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) h.continuousOn hy
  exact ⟨v,⟨hv,he⟩,fun w hw => Jmono.injective (hw.2.trans he.symm)⟩

theorem integral_vertex : ∫ v in (0:ℝ)..1, 1 / L v ^ 2 = J 1 - J 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => Jderiv v)
  apply Continuous.intervalIntegrable
  exact continuous_const.div (by unfold L; fun_prop) fun v => pow_ne_zero _ (Lpos v).ne'

theorem Hlim : Tendsto H atTop (𝓝 (π/2)) := by
  have h : Tendsto (fun t : ℝ => t/(1+t^2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using by positivity
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      field_simp
      nlinarith
  unfold H
  simpa only [zero_add] using h.add (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

def Jtop := (√18)^3 / 2 * (π/2)

theorem integral_ag : ∫ v in Ioi (0:ℝ), 1 / L v ^ 2 = Jtop - J 0 := by
  refine integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => Jderiv x) (fun x _ => by positivity) ?_
  have h : Tendsto (fun v : ℝ => v-2/3) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [eventually_ge_atTop (x+2/3)] with v hv using by linarith
  exact (Hlim.comp (h.const_mul_atTop (by positivity : 0 < √18))).const_mul _

def intensity (a b c x : ℝ) :=
  1 - a*(1-x^2) + (4*b/3)*(1-x^3) - (c/2)*(1-x^4)

theorem physical_profile (a b c : ℝ) :
    Phys a b c ↔ 0 < b ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      0 < intensity a b c x ∧ 0 < q a b c x := by
  constructor
  · rintro ⟨hb,hs,hq⟩
    refine ⟨hb,fun x hx hx' => ⟨?_,hq x hx hx'⟩⟩
    have he : intensity a b c x =
        1 - cost a b c + x^2*(2*q a b c (x/2)+q a b c x)/3 := by
      unfold intensity cost q
      ring
    rw [he]
    have h1 := hq (x/2) (by linarith) (by linarith)
    have h2 := hq x hx hx'
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hs) (by positivity)
  · rintro ⟨hb,h⟩
    refine ⟨hb,?_,fun x hx hx' => (h x hx hx').2⟩
    have h0 := (h 0 le_rfl (by norm_num)).1
    norm_num [intensity] at h0
    unfold cost
    linarith
