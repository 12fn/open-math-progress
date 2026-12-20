import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Width estimates in an arbitrary orthonormal coordinate frame. -/
namespace Packing
noncomputable section

abbrev Pt := ℝ × ℝ
def r : ℝ := Real.sqrt 3
def q : ℝ := 2*r - 3
lemma rpos : 0 < r := by unfold r; positivity
lemma rsq : r^2 = 3 := Real.sq_sqrt (by norm_num)
lemma rlo : 173/100 < r := by nlinarith [rsq, rpos]
lemma rhi : r < 26/15 := by nlinarith [rsq]
lemma qpos : 0 < q := by unfold q; linarith [rlo]
lemma qsmall : q < 7/15 := by unfold q; linarith [rhi]
lemma qr : q*(2+r) = r := by unfold q; nlinarith [rsq]
lemma qval : q + q^2 = 18 - 10 * Real.sqrt 3 := by
  change q + q^2 = 18 - 10*r
  unfold q
  nlinarith [rsq]

def N (a : Pt) := a.1^2 + a.2^2
def L (a : Pt) := |a.1| + |a.2|
def dot (a b : Pt) := a.1*b.1 + a.2*b.2
def det (a b : Pt) := a.1*b.2 - a.2*b.1

structure Triple (a b c : Pt) : Prop where
  ha : N a = 1
  hb : N b = 1
  hc : N c = 1
  zero : a + b + c = 0

variable {a b c : Pt}

lemma Triple.cyc (h : Triple a b c) : Triple b c a :=
  ⟨h.hb,h.hc,h.ha, by rw [add_comm _ a, ← add_assoc, h.zero]⟩

lemma Triple.flip (h : Triple a b c) : Triple c b a :=
  ⟨h.hc,h.hb,h.ha, by rw [add_comm _ a, add_comm c b, ← add_assoc, h.zero]⟩

lemma Triple.nab (h : Triple a b c) : N (a+b) = 1 := by
  rw [eq_neg_of_add_eq_zero_left h.zero]
  simpa [N] using h.hc

lemma Triple.area (h : Triple a b c) : |det a b| = r/2 := by
  have hdot : 2 * dot a b = -1 := by
    have := h.nab
    unfold dot
    simp only [N, Prod.fst_add, Prod.snd_add] at this
    linarith [show a.1^2 + a.2^2 = 1 from h.ha, show b.1^2 + b.2^2 = 1 from h.hb]
  have he : det a b ^ 2 + dot a b ^ 2 = N a * N b := by unfold det dot N; ring
  rw [h.ha, h.hb] at he
  have hd : dot a b = -1/2 := by linarith
  rw [hd] at he
  have h2 : |det a b| ^ 2 = (r/2)^2 := by rw [sq_abs]; linarith [rsq]
  exact le_antisymm (le_of_sq_le_sq h2.le (by linarith [rpos]))
    (le_of_sq_le_sq h2.ge (abs_nonneg _))

lemma Triple.diff (h : Triple a b c) :
    (b.1-c.1)^2 = 3*a.2^2 ∧ (b.2-c.2)^2 = 3*a.1^2 := by
  have ha := h.ha
  have hb := h.hb
  have hc := h.hc
  have hh := h.cyc.nab
  have ea : a = -(b+c) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc, h.zero])
  have hv : N (b-c) = 3 := by
    simp only [N, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
    linarith
  have hz : dot a (b-c) = 0 := by
    rw [ea]
    simp only [N, dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_neg, Prod.snd_neg] at *
    linarith
  generalize hw : b-c = w at hv hz
  change (b-c).1^2 = 3*a.2^2 ∧ (b-c).2^2 = 3*a.1^2
  rw [hw]
  unfold N at ha hv
  unfold dot at hz
  constructor
  · linear_combination (a.1*w.1-a.2*w.2)*hz + a.2^2*hv - w.1^2*ha
  · linear_combination (a.2*w.2-a.1*w.1)*hz + a.1^2*hv - w.2^2*ha

def Axis (v : Pt) := v.1 = 0 ∨ v.2 = 0

def Aligned (a b c : Pt) := Axis a ∨ Axis b ∨ Axis c

lemma cap_at_max (h : Triple a b c) (hb : |b.1| ≤ |a.1|) (hc : |c.1| ≤ |a.1|) :
    2+r ≤ L a + L b + L c ∧ (L a + L b + L c = 2+r → Aligned a b c) := by
  have hs : a.1 + b.1 + c.1 = 0 := congrArg Prod.fst h.zero
  have hx : |b.1-c.1| ≤ |a.1| := by
    have b1 := abs_le.mp hb
    have c1 := abs_le.mp hc
    rw [abs_le]
    rcases le_total 0 a.1 with ht|ht
    · rw [abs_of_nonneg ht] at *
      constructor <;> linarith
    · rw [abs_of_nonpos ht] at *
      constructor <;> linarith
  have hu : a.1^2+a.2^2 = 1 := h.ha
  have hv : |a.1|^2+|a.2|^2 = 1 := by simpa only [sq_abs]
  have h3 : 3*a.2^2 ≤ a.1^2 := by rw [← h.diff.1, sq_le_sq]; exact hx
  have hm : r/2 ≤ |a.1| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    linarith [rsq]
  have ht : 0 ≤ 1 - |a.1| := by nlinarith [sq_nonneg |a.2|]
  have hpos : 0 ≤ (8+4*r)*(|a.1|-r/2)*(1-|a.1|) :=
      mul_nonneg (mul_nonneg (by linarith [rpos]) (sub_nonneg.mpr hm)) ht
  have hid : |a.2|^2 - (7+4*r)*(1-|a.1|)^2 =
        (8+4*r)*(|a.1|-r/2)*(1-|a.1|) := by
      linear_combination hv + 2*(1-|a.1|)*rsq
  have hlin : (2+r)*(1-|a.1|) ≤ |a.2| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [mul_pow, show (2+r)^2 = 7+4*r by nlinarith [rsq]]
    linarith
  have hy : r*|a.1| ≤ |b.2-c.2| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [mul_pow, sq_abs, sq_abs, rsq, h.diff.2]
  have hx' : |a.1| ≤ |b.1|+|c.1| := by
    rw [show a.1 = -(b.1+c.1) by linarith, abs_neg]
    exact abs_add_le _ _
  constructor
  · unfold L
    linarith [abs_sub b.2 c.2]
  intro he
  unfold L at he
  have heq : (2+r)*(1-|a.1|) = |a.2| := by linarith [abs_sub b.2 c.2]
  have hp : (8+4*r)*(|a.1|-r/2)*(1-|a.1|) = 0 := by
    rw [← hid,← heq,mul_pow,show (2+r)^2 = 7+4*r by nlinarith [rsq]]
    ring
  rcases mul_eq_zero.mp hp with h0|h1
  · have hz := (mul_eq_zero.mp h0).resolve_left (by linarith [rpos])
    have h2 : a.1^2 = 3/4 := by
      rw [← sq_abs,show |a.1| = r/2 by linarith]
      linarith [rsq]
    have hsum : (b.1+c.1)^2 = a.1^2 := by rw [show b.1+c.1 = -a.1 by linarith]; ring
    have he0 : b.1*c.1 = 0 := by linarith [h.diff.1]
    rcases mul_eq_zero.mp he0 with eb|ec
    · exact Or.inr (Or.inl (Or.inl eb))
    · exact Or.inr (Or.inr (Or.inl ec))
  · rw [h1,mul_zero] at heq
    exact Or.inl (Or.inr (abs_eq_zero.mp heq.symm))

lemma cap_full (h : Triple a b c) :
    2+r ≤ L a + L b + L c ∧ (L a + L b + L c = 2+r → Aligned a b c) := by
  have rot (p q s : Pt)
      (h' : 2+r ≤ L q + L s + L p ∧ (L q + L s + L p = 2+r → Aligned q s p)) :
      2+r ≤ L p + L q + L s ∧ (L p + L q + L s = 2+r → Aligned p q s) := by
    refine ⟨by linarith [h'.1],fun he => ?_⟩
    rcases h'.2 (by linarith) with hq|hs|hp
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr hs)
    · exact Or.inl hp
  rcases le_total |a.1| |b.1| with ha|hb
  · rcases le_total |b.1| |c.1| with hb|hc
    · exact rot _ _ _ (rot _ _ _ (cap_at_max h.cyc.cyc (ha.trans hb) hb))
    · exact rot _ _ _ (cap_at_max h.cyc hc ha)
  · rcases le_total |a.1| |c.1| with ha|hc
    · exact rot _ _ _ (rot _ _ _ (cap_at_max h.cyc.cyc ha (hb.trans ha)))
    · exact cap_at_max h hb hc

lemma cap (h : Triple a b c) : 2+r ≤ L a + L b + L c := (cap_full h).1
