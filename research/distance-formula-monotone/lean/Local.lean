import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace AK
open Set Real
set_option maxHeartbeats 1000000

def cub (a b c d x : ℝ) := a + b*x + c*x^2 + d*x^3
def dc (b c d x : ℝ) := b + 2*c*x + 3*d*x^2

lemma cubicD (a b c d x : ℝ) : HasDerivAt (cub a b c d) (dc b c d x) x := by
  have h := hasDerivAt_id' x
  convert (((hasDerivAt_const x a).fun_add (h.const_mul b)).fun_add
    ((h.fun_pow 2).const_mul c)).fun_add ((h.fun_pow 3).const_mul d) using 1
  all_goals try rfl
  unfold dc
  ring

structure Law where
  p : ℝ → ℝ
  q : ℝ → ℝ
  dp : ℝ → ℝ
  dq : ℝ → ℝ
  hp : ∀ x, HasDerivAt p (dp x) x
  hq : ∀ x, HasDerivAt q (dq x) x
  pos : ∀ x, 0 ≤ x → 0 < q x

def Law.n (L : Law) (x : ℝ) :=
  L.p x * L.q x + 6*x*(L.dp x * L.q x - L.p x * L.dq x)
def Law.r (L : Law) (x : ℝ) := √(1+x) * L.n x / L.q x ^ 2
def Law.f (L : Law) (t : ℝ) := t * (L.p (t^6) / L.q (t^6))
def weight (t : ℝ) := 1 / √(1+t^6)
def exactF (t : ℝ) := ∫ s in (0:ℝ)..t, weight s

lemma fd (L : Law) (t : ℝ) :
    HasDerivAt L.f (L.r (t^6) * weight t) t := by
  have h := (hasDerivAt_id' t).fun_pow 6
  have q := L.pos (t^6) (by positivity)
  have s : 0 < √(1+t^6) := by positivity
  convert (hasDerivAt_id' t).fun_mul (((L.hp _).comp t h).fun_div
    ((L.hq _).comp t h) q.ne') using 1
  all_goals try rfl
  simp only [Function.comp_apply, Law.r, Law.n, weight]
  field_simp
  ring

lemma exactD (t : ℝ) : HasDerivAt exactF (weight t) t := by
  have h : Continuous weight := continuous_const.div
    (continuous_const.add (continuous_id'.pow 6)).sqrt (by intro x; positivity)
  exact intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable _ _) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

def Law.H (L : Law) (dn x : ℝ) :=
  (L.n x + 2*(1+x)*dn)*L.q x - 4*(1+x)*L.n x*L.dq x

lemma rd (L : Law) {x dn : ℝ} (hx : 0 ≤ x) (h : HasDerivAt L.n dn x) :
    HasDerivAt L.r (L.H dn x / (2 * √(1+x) * L.q x ^ 3)) x := by
  have s : 0 < √(1+x) := by positivity
  have q := L.pos x hx
  have g := ((hasDerivAt_const x (1:ℝ)).fun_add (hasDerivAt_id' x)).sqrt (by dsimp; positivity)
  convert (g.fun_mul h).fun_div ((L.hq x).fun_pow 2) (by positivity) using 1
  all_goals try rfl
  unfold Law.H
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1+x)]
  ring

lemma dnLaw (L : Law) (x e g : ℝ) (ep : HasDerivAt L.dp e x) (gq : HasDerivAt L.dq g x) :
    HasDerivAt L.n
    (L.dp x * L.q x + L.p x * L.dq x +
      (6 * (L.dp x * L.q x - L.p x * L.dq x) + 6*x*(e * L.q x - L.p x * g))) x := by
  have p := L.hp x
  have q := L.hq x
  convert (p.fun_mul q).fun_add (((hasDerivAt_id' x).const_mul 6).fun_mul
    ((ep.fun_mul q).fun_sub (p.fun_mul gq))) using 1
  all_goals try rfl
  ring

lemma dcD (b c d x : ℝ) : HasDerivAt (dc b c d) (2*c + 6*d*x) x := by
  have h := hasDerivAt_id' x
  convert ((hasDerivAt_const x b).fun_add (h.const_mul (2*c))).fun_add
    ((h.fun_pow 2).const_mul (3*d)) using 1
  all_goals try rfl
  ring

def law (a b c d e f : ℝ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) : Law :=
  ⟨cub 1 a b c, cub 1 d e f, dc a b c, dc d e f, cubicD 1 a b c, cubicD 1 d e f,
    by intro x hx; unfold cub; positivity⟩
def E := law (4222975319/1599088274/2) (1138125153117/1288865148844/2)
    (7433983569773/139933930445920/2) (635916643/456882364)
    (14505955555/28326706568) (44686179629/1133068262720)
    (by positivity) (by positivity) (by positivity)
def P := law (1320/1000) (4415/10000) (2656/100000)
    (1392/1000) (5121/10000) (3944/100000)
    (by positivity) (by positivity) (by positivity)

def polyH (a b c d e f : ℝ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (x : ℝ) :=
  let L := law a b c d e f hd he hf
  L.H (L.dp x * L.q x + L.p x * L.dq x +
    (6 * (L.dp x * L.q x - L.p x * L.dq x) +
    6*x*((2*b+6*c*x) * L.q x - L.p x * (2*e+6*f*x)))) x

lemma rpos {a b c d e f x : ℝ} {hd : 0 < d} {he : 0 < e} {hf : 0 < f}
    (hx : 0 ≤ x) (h : 0 < polyH a b c d e f hd he hf x) :
    0 < deriv (law a b c d e f hd he hf).r x := by
  let L := law a b c d e f hd he hf
  have D := rd L hx (dnLaw L x _ _ (dcD a b c x) (dcD d e f x))
  rw [D.deriv]
  exact div_pos h (mul_pos (by positivity) (pow_pos (L.pos x hx) _))

lemma rcont {a b c d e f x : ℝ} {hd : 0 < d} {he : 0 < e} {hf : 0 < f}
    (hx : 0 ≤ x) : ContinuousAt (law a b c d e f hd he hf).r x := by
  exact (rd _ hx (dnLaw _ x _ _ (dcD a b c x) (dcD d e f x))).continuousAt

lemma exactMono : StrictMonoOn E.r (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (rcont hx).continuousWithinAt
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  unfold E
  apply rpos hx.le
  suffices 0 < x^6 * (87401760200190575178577934069271342321536960 +
      85032688830858341502549475244674290772523120*x +
      17750122351090091866903446281894702151145000*x^2 +
      310639070034267941688745723887640710875891*x^3) / 1959075026242880^3 by
    convert this using 1
    dsimp [polyH, law, Law.H, Law.n, cub, dc]
    ring
  positivity

lemma printedMono : StrictMonoOn P.r (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (rcont (le_trans zero_le_one hx)).continuousWithinAt
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  unfold P
  apply rpos (le_trans zero_le_one hx.le)
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx.le
  dsimp [polyH, law, Law.H, Law.n, cub, dc]
  ring_nf
  positivity

lemma printedBelow : P.r (11/10) < 1 := by
  have h : √(1+(11:ℝ)/10) < 14492/10000 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  unfold Law.r
  apply lt_of_lt_of_le (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h
    (by norm_num [P, Law.n,law,cub,dc])) (by norm_num [P,law,cub]))
  norm_num [P, Law.n, law, cub, dc]

lemma start : E.r 0 = 1 := by norm_num [E, Law.r, Law.n, law, cub]
end AK
