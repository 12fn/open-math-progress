import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Region
set_option maxHeartbeats 800000

/-- b is beta. The two identities are equation (1) in inverse coordinates. -/
structure Model (a r w b : ℝ) (B : ℝ → ℝ) : Prop where
  inflation : 0 < a
  payout : a < r
  small : r < 1
  prob : 1/2 < w
  subfair : w * (1+r) ≤ 1
  beta : b * (1+r) = 1+a
  cap : ∀ x, 0 ≤ x → B x ≤ 1
  goal : B 1 = 1
  low : ∀ x, 0 ≤ x → x ≤ 1 → B (b*x) = w*B x
  high : ∀ x, 0 ≤ x → b+r*b*x < 1 → B (b+r*b*x) = w+(1-w)*B x

def Improvement (a r w : ℝ) (B : ℝ → ℝ) : Prop :=
  ∃ f s : ℝ, 0 < f ∧ f < 1 ∧ 0 < s ∧ s < f ∧
    B f < w * B ((f+r*s)/(1+a)) + (1-w)*B ((f-s)/(1+a))

variable {a r w b : ℝ} {B : ℝ → ℝ}
variable (h : Model a r w b B)
include h

lemma facts : 0 < r ∧ 0 < b ∧ b < 1 ∧ 0 < w ∧ w < 1 ∧ w*(1+a) ≤ b := by
  have ha := h.inflation
  have hr := h.payout
  have hw := h.prob
  have hb := h.beta
  have hs := h.subfair
  have hb0 : 0 < b := pos_of_mul_pos_left (by linarith : 0 < b*(1+r)) (by linarith)
  have hwb : w*(1+a) ≤ b := by
    rw [← hb, mul_left_comm]
    exact mul_le_of_le_one_right hb0.le hs
  refine ⟨by linarith, hb0, ?_, by linarith, ?_, hwb⟩
  · nlinarith [mul_lt_mul_of_pos_right hr hb0]
  · nlinarith

lemma bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) : (1+a)*B x ≤ x := by
  obtain ⟨hr,hb,hb1,hw,hw1,hwb⟩ := facts h
  have ha := h.inflation
  have ht := h.beta
  have hs := h.subfair
  have iter (n : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy1 : y < 1) :
      (1+a)*B y ≤ y + (1+a)*w^n := by
    induction n generalizing y with
    | zero =>
      rw [pow_zero]
      nlinarith [h.cap y hy]
    | succ n ih =>
      rw [pow_succ]
      by_cases e : y ≤ b
      · let z := y/b
        have hz : 0 ≤ z := div_nonneg hy hb.le
        have hz1 : z ≤ 1 := (div_le_one hb).mpr e
        have eq : b*z = y := mul_div_cancel₀ y hb.ne'
        have hl := h.low z hz hz1
        rw [eq] at hl
        rw [hl]
        have hh : (1+a)*B z ≤ (1+a)*z + (1+a)*w^n := by
          rcases hz1.eq_or_lt with t|t
          · rw [t,h.goal]
            linarith [show 0 ≤ (1+a)*w^n by positivity]
          · nlinarith [ih z hz t]
        nlinarith only [mul_le_mul_of_nonneg_left hh hw.le, mul_le_mul_of_nonneg_right hwb hz, eq]
      · let z := (y-b)/(r*b)
        have hz : 0 ≤ z := div_nonneg (by linarith) (by positivity)
        have hz1 : z < 1 := (div_lt_one (by positivity : 0 < r*b)).mpr (by linarith)
        have eq : b+r*b*z = y := by unfold z; rw [mul_div_cancel₀ _ (by positivity)]; ring
        have hh := h.high z hz (by rw [eq]; exact hy1)
        rw [eq] at hh
        rw [hh]
        have main : (1+a)*w+(1-w)*z ≤ y := by
          have ez : (1+a)*w+(1-w)*(1+a)*z ≤ y :=
            by nlinarith only [eq, ht, mul_le_mul_of_nonneg_right hwb (sub_nonneg.mpr hz1.le),
              congrArg (fun t => t*z) ht]
          nlinarith [mul_nonneg (sub_nonneg.mpr hw1.le) (mul_nonneg ha.le hz)]
        have pw : 0 ≤ (1+a)*w^n := by positivity
        nlinarith only [main, mul_le_mul_of_nonneg_left (ih z hz hz1) (sub_nonneg.mpr hw1.le),
          mul_le_mul_of_nonneg_right (show 1-w ≤ w by linarith [h.prob]) pw]
  by_contra! hn
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one
    (show 0 < ((1+a)*B x-x)/(1+a) from div_pos (by linarith) (by positivity)) hw1
  rw [lt_div_iff₀ (by positivity : 0 < 1+a)] at hn'
  linarith [iter n x hx hx1]

lemma scaled (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) : B (b^n*x) = w^n*B x := by
  obtain ⟨_,hb,hb1,_⟩ := facts h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, h.low _ (by positivity)
      ((mul_le_of_le_one_left hx (pow_le_one₀ hb.le hb1.le)).trans hx1), ih, pow_succ', mul_assoc]

lemma from_addition {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u+v < 1)
    (gap : B (u+v) < B u+B v) : Improvement a r w B := by
  obtain ⟨hr,hb,hb1,hw,hw1,_⟩ := facts h
  have ha := h.inflation
  have ht := h.beta
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1-b)/(r*b) from div_pos (by linarith) (by positivity)) hb1
  rw [lt_div_iff₀ (by positivity : 0 < r*b)] at hn
  let U := b^n*u
  let V := b^n*v
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  have s : U+V < b^n := by
    unfold U V
    rw [← mul_add]
    exact mul_lt_of_lt_one_right (by positivity) huv
  have hV1 : V < 1 := by linarith [pow_le_one₀ (n:=n) hb.le hb1.le]
  have small : b+r*b*(U+V) < 1 := by
    nlinarith only [hn, mul_lt_mul_of_pos_left s (show 0 < r*b by positivity)]
  have gap' : B (U+V) < B U+B V := by
    unfold U V
    rw [← mul_add, scaled h _ (by linarith) huv.le, scaled h _ hu.le (by linarith),
      scaled h _ hv.le (by linarith), ← mul_add]
    exact mul_lt_mul_of_pos_left gap (by positivity)
  let x := b+r*b*U
  let y := b*V
  let f := b*(x+r*y)
  let bet := b*(x-y)
  have xy : x+r*y = b+r*b*(U+V) := by unfold x y; ring
  have x1 : x+r*y < 1 := xy.trans_lt small
  have y0 : 0 < y := by unfold y; positivity
  have yx : y < x := by unfold x y; nlinarith [mul_pos (mul_pos hr hb) hU]
  have x0 := y0.trans yx
  have xlt : x < 1 := by nlinarith
  have f1 : f < 1 := mul_lt_one_of_nonneg_of_lt_one_left (by positivity) hb1 x1.le
  have bet0 : 0 < bet := mul_pos hb (by linarith)
  have betf : bet < f := by unfold bet f; nlinarith [mul_pos (mul_pos hb hr) y0]
  refine ⟨f, bet, bet0.trans betf, f1, bet0, betf, ?_⟩
  have win : (f+r*bet)/(1+a) = x := by
    rw [div_eq_iff (by positivity : 1+a ≠ 0), ← ht]
    unfold f bet
    ring
  have lose : (f-bet)/(1+a) = y := by
    rw [div_eq_iff (by positivity : 1+a ≠ 0), ← ht]
    unfold f bet
    ring
  rw [win,lose,show B f = w*B (x+r*y) from h.low _ (by positivity) x1.le,
      xy,h.high _ (by positivity) small, show B x = _ from h.high U hU.le xlt,
      show B y = _ from h.low V hV.le hV1.le]
  nlinarith only [mul_lt_mul_of_pos_left gap' (show 0 < w*(1-w) from mul_pos hw (by linarith))]

theorem criterion (br : b < r)
    (bad : (1-w)^2*B ((1-r)/r^2) < w*(2*w-1)) : Improvement a r w B := by
  obtain ⟨hr,hb,hb1,hw,hw1,_⟩ := facts h
  have hs := h.small
  let d := (1-r)/r^2
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  have hbr : b+r*b*d = b/r := by unfold d; field_simp; ring
  have h1 : b+r*b*d < 1 := hbr.trans_lt ((div_lt_one hr).mpr br)
  let z := b/r
  have hz : 0 < z := by unfold z; positivity
  have hz1 : z < 1 := (div_lt_one hr).mpr br
  have loss : w*B (r*z) > (1-w)*B z := by
    have ez : r*z = b := mul_div_cancel₀ _ hr.ne'
    have B_b : B b = w := by simpa [h.goal] using h.low 1 (by linarith) le_rfl
    rw [ez, B_b]
    unfold z
    rw [← hbr, h.high _ hd.le h1]
    unfold d
    nlinarith only [bad]
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1-b)/(r*b) from div_pos (by linarith) (by positivity)) hb1
  rw [lt_div_iff₀ (by positivity : 0 < r*b)] at hm
  let u := b^m*z
  have hu : 0 < u := by unfold u; positivity
  have hu1 : b+r*b*u < 1 := by
    have hlt : u < b^m := mul_lt_of_lt_one_right (by positivity) hz1
    nlinarith only [hm, mul_lt_mul_of_pos_left hlt (show 0 < r*b by positivity)]
  refine from_addition h hb (by positivity) hu1 ?_
  have B_b : B b = w := by simpa [h.goal] using h.low 1 (by linarith) le_rfl
  rw [h.high _ hu.le hu1, B_b, show r*b*u = b*(b^m*(r*z)) by unfold u; ring,
      h.low _ (by positivity) (by
        exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hb.le hb1.le)).trans
          (by nlinarith : r*z ≤ 1))]
  unfold u
  rw [scaled h z hz.le hz1.le m, scaled h (r*z) (by positivity) (by nlinarith) m]
  nlinarith only [mul_lt_mul_of_pos_left loss (show 0 < w^m by positivity)]

theorem open_region (br : b < r)
    (bad : (1-w)^2*((1-r)/r^2) < (1+a)*w*(2*w-1)) : Improvement a r w B := by
  obtain ⟨hr,hb,hb1,hw,hw1,_⟩ := facts h
  have hs := h.small
  have ha := h.inflation
  have hd : (1-r)/r^2 < 1 := by
    rw [div_lt_one (by positivity : 0 < r^2)]
    nlinarith [h.beta, mul_lt_mul_of_pos_right br hr]
  have v := bound h _ (div_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg r)) hd
  apply criterion h br
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+a by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left v (sq_nonneg (1-w)), bad]

theorem fair_edge (br : b < r) (fair : w*(1+r) = 1) : Improvement a r w B := by
  obtain ⟨hr,hb,hb1,hw,hw1,_⟩ := facts h
  have hs := h.small
  have ha := h.inflation
  apply open_region h br
  have e : 1-w = w*r := by linarith
  rw [e, show (w*r)^2*((1-r)/r^2) = w^2*(1-r) by field_simp,
    show 2*w-1 = w*(1-r) by linarith]
  nlinarith only [mul_pos ha (mul_pos (pow_pos hw 2) (sub_pos.mpr hs))]
#print axioms open_region
#print axioms fair_edge
end Region
