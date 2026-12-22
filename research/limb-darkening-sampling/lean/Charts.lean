import Transport
noncomputable section
namespace Sing
open MeasureTheory Set Real
open scoped ENNReal
open ENNReal (ofReal)

def D := 12 + J 1 - J 0
lemma Dgt : 12 < D := by unfold D; linarith [Jmono (by norm_num : (0:ℝ) < 1)]

def coord (y x r : ℝ) : Space := ((y,x),r+(y-x))
def dir (u p r : ℝ) : Space :=
  if u ≤ 12 then coord (2*u*p/3) ((u/3-1)*p) r
  else
    let v := Function.invFun J (12+J 1-u)
    coord (4*v*p/(3*L v)) (p/(2*L v)) r

def e (t : ℝ) := (3/2) / (1/2+t)
def j (t : ℝ) := 12+J 1-J t

lemma dE (t : ℝ) (ht : -3/8 ≤ t) (y r : ℝ) :
    dir (e t) (y*(1/2+t)) r = coord y (-1*y*t) r := by
  have hk : 0 < 1/2+t := by linarith
  have hu : e t ≤ 12 := (div_le_iff₀ hk).mpr (by linarith)
  rw [dir, if_pos hu]
  unfold e
  have hn : 0 < 1+2*t := by linarith
  have hn' : 0 < 1+t*2 := by linarith
  congr 1 <;> field_simp
  ring

lemma dV (t : ℝ) (ht : t < 1) (x r : ℝ) :
    dir (j t) (x*(2*L t)) r = coord (8/3*x*t) x r := by
  have hu : ¬j t ≤ 12 := by unfold j; linarith [Jmono ht]
  rw [dir, if_neg hu]
  dsimp only
  rw [show 12+J 1-j t = J t by unfold j; ring, Function.leftInverse_invFun Jmono.injective t]
  have := Lpos t
  congr 1 <;> field_simp
  ring

def T (f : Space → ℝ≥0∞) (u : ℝ) := triangle (fun p r => f (dir u p r))

lemma dirMeas (f : Space → ℝ≥0∞) (hf : Measurable f) (u : ℝ) :
    Measurable (Function.uncurry (fun p r => f (dir u p r))) := by
  unfold Function.uncurry dir coord
  split <;> fun_prop

def W (f : Space → ℝ≥0∞) (y x r : ℝ) :=
  (body Phys).indicator f (coord y x r)
def WE (f : Space → ℝ≥0∞) (y x r : ℝ) :=
  if 2*x ≤ 3*y/4 then W f y x r else 0
def WV (f : Space → ℝ≥0∞) (x y r : ℝ) :=
  if 3*y/4 < 2*x then W f y x r else 0

lemma Wmeas (f : Space → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : Space => W f z.1.1 z.1.2 z.2) :=
  (hf.indicator physMeas).comp (show Measurable (fun z : Space => coord z.1.1 z.1.2 z.2)
    by unfold coord; fun_prop)

lemma WEmeas (f : Space → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : Space => WE f z.1.1 z.1.2 z.2) := by
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (Wmeas f hf) measurable_const

lemma WVmeas (f : Space → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : Space => WV f z.1.1 z.1.2 z.2) := by
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
    ((Wmeas f hf).comp (show Measurable (fun z : Space => (z.1.swap,z.2)) by fun_prop)) measurable_const

lemma partitionLaw (f : Space → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in body Phys, f z) =
    (∫⁻ y, ∫⁻ x, ∫⁻ r, WE f y x r) + (∫⁻ x, ∫⁻ y, ∫⁻ r, WV f x y r) := by
  have ha : (∫⁻ z in body Phys, f z) =
      ∫⁻ a : ℝ × ℝ, ∫⁻ r, W f a.1 a.2 r := by
    rw [← lintegral_indicator physMeas, Measure.volume_eq_prod,
      lintegral_prod _ (hf.indicator physMeas).aemeasurable]
    apply lintegral_congr
    intro a
    exact (lintegral_add_right_eq_self (fun r => (body Phys).indicator f (a,r)) (a.1-a.2)).symm
  let A (z : Space) := WE f z.1.1 z.1.2 z.2
  let B (z : Space) := WV f z.1.2 z.1.1 z.2
  have hA : Measurable A := WEmeas f hf
  have hB : Measurable B := (WVmeas f hf).comp
    (show Measurable (fun z : Space => (z.1.swap,z.2)) by fun_prop)
  have h (a : ℝ × ℝ) : (∫⁻ r, W f a.1 a.2 r) =
      (∫⁻ r, A (a,r)) + ∫⁻ r, B (a,r) := by
    rcases le_or_gt (2*a.2) (3*a.1/4) with h|h
    · simp [A,B,WE,WV,h,not_lt.mpr h]
    · simp [A,B,WE,WV,h,not_le.mpr h]
  rw [ha]
  simp_rw [h]
  rw [Measure.volume_eq_prod, lintegral_add_left hA.lintegral_prod_right',
    lintegral_prod _ hA.lintegral_prod_right'.aemeasurable,
    lintegral_prod_symm _ hB.lintegral_prod_right'.aemeasurable]

lemma noY (f : Space → ℝ≥0∞) (y x r : ℝ) (hy : y ≤ 0) : W f y x r = 0 := by
  apply indicator_of_notMem
  intro h
  change Phys _ (3*y/4) _ at h
  linarith [h.1]

lemma endLaw (f : Space → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, ∫⁻ x, ∫⁻ r, WE f y x r) =
    ∫⁻ t in Ici (-3/8:ℝ), ofReal (|(-1:ℝ)| / (1/2+t)^2) * T f (e t) := by
  refine disintegrate _ (WEmeas f hf) (by norm_num : (-1:ℝ) ≠ 0) measurableSet_Ici
    (k := fun t => 1/2+t) (by intro t ht; change -3/8 ≤ t at ht; linarith)
    ?_ (fun t p r => f (dir (e t) p r)) (fun t => dirMeas f hf _) ?_
  · intro y hy x r
    simp [WE,noY f y x r hy]
  intro y hy t r
  have hh : 2*(-1*y*t) ≤ 3*y/4 ↔ -3/8 ≤ t := by
    have hm : y*(-3/8) ≤ y*t ↔ -3/8 ≤ t := mul_le_mul_iff_right₀ hy
    rw [← hm]
    constructor <;> intro <;> linarith
  unfold WE
  by_cases ht : -3/8 ≤ t
  · rw [if_pos (hh.mpr ht), indicator_of_mem (show t ∈ Ici _ from ht)]
    have hem : coord y (-1*y*t) r ∈ body Phys ↔ r ∈ Ioo (y*(1/2+t)) 1 := by
      change Phys (r+(y-(-1*y*t))) (3*y/4) (2*(-1*y*t)) ↔ _
      rw [physical_iff]
      simp only [hh.mpr ht, not_lt.mpr (hh.mpr ht), false_and, or_false, true_and,
        mem_Ioo, cost, q, one_pow, mul_one]
      constructor <;> intro <;> repeat' first | constructor | linarith
    simp only [W,indicator,hem,dE t ht]
  · rw [if_neg (mt hh.mp ht), indicator_of_notMem (show t ∉ Ici _ from ht)]

lemma vertexLaw (f : Space → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, ∫⁻ r, WV f x y r) =
    ∫⁻ t in unitI, ofReal (|(8/3:ℝ)| / (2*L t)^2) * T f (j t) := by
  refine disintegrate _ (WVmeas f hf) (by norm_num : (8/3:ℝ) ≠ 0) measurableSet_Ioo
    (k := fun t => 2*L t) (fun t _ => mul_pos (by norm_num) (Lpos t))
    ?_ (fun t p r => f (dir (j t) p r)) (fun t => dirMeas f hf _) ?_
  · intro x hx y r
    unfold WV
    split
    · exact noY _ _ _ _ (by linarith)
    · rfl
  intro x hx t r
  have hh : 3*(8/3*x*t)/4 < 2*x ↔ t < 1 := by
    have hm : x*t < x*1 ↔ t < 1 := mul_lt_mul_iff_right₀ hx
    rw [← hm]
    constructor <;> intro <;> linarith
  unfold WV
  by_cases ht : t ∈ unitI
  · rw [if_pos (hh.mpr ht.2),indicator_of_mem ht]
    have hem : coord (8/3*x*t) x r ∈ body Phys ↔ r ∈ Ioo (x*(2*L t)) 1 := by
      change Phys (r+(8/3*x*t-x)) (3*(8/3*x*t)/4) (2*x) ↔ _
      rw [physical_iff]
      have hp := ht.1
      have h1 : 0 < 3*(8/3*x*t)/4 := by positivity
      simp only [h1, hh.mpr ht.2, not_le.mpr (hh.mpr ht.2), false_and, false_or, true_and,
        mem_Ioo, cost,L]
      have hm : x*(2*(t^2-4*t/3+1/2)) < r ↔ x*(x*(2*(t^2-4*t/3+1/2))) < x*r :=
        (mul_lt_mul_iff_right₀ hx).symm
      rw [hm]
      constructor <;> intro <;> constructor <;> linarith
    simp only [W,indicator,hem,dV t ht.2]
  · rw [indicator_of_notMem ht]
    split
    · rename_i h
      have h0 : t ≤ 0 := le_of_not_gt fun hp => ht ⟨hp,hh.mp h⟩
      exact noY _ _ _ _ (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)
    · rfl
