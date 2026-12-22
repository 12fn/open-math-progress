import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Heat
noncomputable section

structure Stage where
  H : ℝ
  c : ℝ
  p : ℝ
  hc : 0 < c

def D (e : Stage) (w : ℝ) := 1 + e.c * w
def rise (e : Stage) (w t : ℝ) := 2 * (e.H - t) / D e w

theorem posD (e : Stage) {w : ℝ} (hw : 0 < w) : 0 < D e w :=
  add_pos one_pos (mul_pos e.hc hw)

-- Equivalence to the arithmetic mean and both energy balances.
theorem model (e : Stage) (w t b k d : ℝ) (hw : 0 < w) (hb : 0 < b)
    (hk : 0 < k) (hc : e.c = 2/k + 1/b) :
    w*d = k*((e.H-(t+d))+(e.H-w*d/b-t))/2 ↔ d = rise e w t := by
  unfold rise
  rw [eq_div_iff (posD e hw).ne']
  unfold D
  rw [hc]
  field_simp
  constructor <;> intro h <;> linarith

def coeff (e : Stage) (w t s : ℝ) :=
  (2 / D e w) * (t + rise e w t + t - s)

theorem measured (e : Stage) (w t s : ℝ) (hne : e.H - t ≠ 0) :
    coeff e w t s = rise e w t * (t + rise e w t + t - s) / (e.H - t) := by
  unfold coeff rise
  rw [eq_div_iff hne]
  ring

theorem duty (e : Stage) {w s : ℝ} {t : ℝ → ℝ} (hw : 0 < w)
    (ht : HasDerivAt (fun x => x * t x) (s/2) w) :
    HasDerivAt (fun x => x * rise e x (t x)) (coeff e w (t w) s / 2) w := by
  have hn := (posD e hw).ne'
  have h := ((((hasDerivAt_id' w).mul_const e.H).sub ht).const_mul 2).div
    ((hasDerivAt_const w (1:ℝ)).add ((hasDerivAt_id' w).const_mul e.c)) hn
  convert h using 1 <;> try rfl
  · ext x
    simp only [Pi.div_apply, Pi.sub_apply, Pi.add_apply, rise, D]
    ring
  · unfold coeff rise
    unfold D at hn ⊢
    simp only [Pi.add_apply, Pi.sub_apply]
    field_simp
    ring

-- A list is stored last exchanger first.
def temp : List Stage → ℝ → ℝ
  | [], _ => 0
  | e::l, w => temp l w + rise e w (temp l w)
def total : List Stage → ℝ → ℝ
  | [], _ => 0
  | e::l, w => total l w + coeff e w (temp l w) (total l w)
def cost : List Stage → ℝ → ℝ
  | [], _ => 0
  | e::l, w => cost l w - e.p * (w * rise e w (temp l w))
def score : List Stage → ℝ → ℝ
  | [], _ => 0
  | e::l, w => score l w + e.p * coeff e w (temp l w) (total l w)

theorem branch (l : List Stage) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun x => x * temp l x) (total l w / 2) w ∧
    HasDerivAt (cost l) (-(score l w) / 2) w := by
  induction l with
  | nil => simp [temp, total, cost, score,
                 hasDerivAt_const]
  | cons e l ih =>
    have h := duty e hw ih.1
    constructor
    · convert ih.1.add h using 1 <;> try rfl
      · ext x
        simp [temp, mul_add]
      · simp [total, add_div]
    · convert ih.2.sub (h.const_mul e.p) using 1 <;> try rfl
      simp only [score]
      ring

def last : List Stage → ℝ → ℝ
  | [], _ => 0
  | e::l, w => (temp (e::l) w - temp l w) *
    (temp (e::l) w + temp l w - last l w) / (e.H - temp l w)

def printed : List Stage → ℝ → ℝ
  | [], _ => 0
  | e::l, w => printed l w + e.p * last (e::l) w

def unitStage (h : ℝ) : Stage := ⟨h, 3, 1, by norm_num⟩
def A := [unitStage 16, unitStage 16, unitStage 16, unitStage 16]
def B := [unitStage 124]

theorem counterexample :
    printed A 1 = 31 ∧ printed B 1 = 31 ∧
    HasDerivAt (fun x => cost A (1+x) + cost B (1-x)) (7/2) 0 := by
  have a : score A 1 = 24 := by
    norm_num [score, total, coeff, temp, rise, D, A, unitStage]
  have b : score B 1 = 31 := by
    norm_num [score, total, coeff, temp, rise, D, B, unitStage]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [printed, last, temp, rise, D, A, unitStage]
  · norm_num [printed, last, temp, rise, D, B, unitStage]
  · have ha := (branch A (show (0:ℝ) < 1+0 by norm_num)).2.comp 0
      ((hasDerivAt_id' (0:ℝ)).const_add 1)
    have hb := (branch B (show (0:ℝ) < 1-0 by norm_num)).2.comp 0
      ((hasDerivAt_id' (0:ℝ)).const_sub 1)
    convert ha.add hb using 1 <;> try rfl
    norm_num [a,b]

def feasible : List Stage → ℝ → Prop
  | [], _ => True
  | e::l, w => feasible l w ∧ temp (e::l) w < e.H ∧
      temp l w < e.H - w * rise e w (temp l w)

theorem step {l : List Stage} {w h : ℝ} (hw : 1/3 < w)
    (hl : feasible l w ∧ temp l w < h) :
    feasible (unitStage h :: l) w ∧ temp (unitStage h :: l) w < h := by
  have hd : 0 < 1 + 3*w := by linarith
  have h₁ : temp l w + 2*(h - temp l w)/(1+3*w) < h := by
    rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hd]
    nlinarith [mul_pos (sub_pos.mpr hl.2) (show 0 < 3*w-1 by linarith)]
  have h₂ : temp l w < h - w*(2*(h-temp l w)/(1+3*w)) := by
    rw [lt_sub_comm, ← mul_div_assoc, div_lt_iff₀ hd]
    nlinarith [mul_pos (sub_pos.mpr hl.2) (show 0 < w+1 by linarith)]
  exact ⟨⟨hl.1, h₁, h₂⟩, h₁⟩

theorem interior (x : ℝ) (lo : -(2/3) < x) (hi : x < 2/3) :
    0 < 1+x ∧ 0 < 1-x ∧ (1+x)+(1-x) = 2 ∧ feasible A (1+x) ∧ feasible B (1-x) := by
  have u : (1:ℝ)/3 < 1+x := by linarith
  have v : (1:ℝ)/3 < 1-x := by linarith
  have a : feasible [] (1+x) ∧ temp [] (1+x) < 16 := by norm_num [feasible,temp]
  have b : feasible [] (1-x) ∧ temp [] (1-x) < 124 := by norm_num [feasible,temp]
  exact ⟨by linarith, by linarith, by ring,
    (step u (step u (step u (step u a)))).1, (step v b).1⟩

def heating : List Stage → ℝ → Prop
  | [], _ => True
  | e::l, w => heating l w ∧ temp l w < e.H ∧ 2 < D e w

lemma bounds {l : List Stage} {w : ℝ} (hl : heating l w) :
    0 ≤ total l w ∧ total l w ≤ 2 * temp l w ∧
    0 ≤ last l w ∧ last l w ≤ total l w ∧
    (1 ≤ l.length → 0 < total l w) ∧
    (2 ≤ l.length → last l w < total l w) := by
  induction l with
  | nil => simp [total, temp, last]
  | cons e l ih =>
    obtain ⟨ok,g,h⟩ := hl
    obtain ⟨s,u,a,b,p,_⟩ := ih ok
    have hd : 0 < D e w := by linarith
    have d : 0 < rise e w (temp l w) :=
      div_pos (mul_pos (by norm_num) (sub_pos.mpr g)) hd
    have r : 0 < 2 / D e w := by positivity
    have q : 2 / D e w < 1 := (div_lt_one hd).mpr h
    have ident : last (e::l) w = coeff e w (temp l w) (last l w) := by
      rw [measured _ _ _ _ (sub_pos.mpr g).ne']
      simp only [last, temp, add_sub_cancel_left]
    rw [ident, total, temp]
    unfold coeff
    have z : 0 < temp l w + rise e w (temp l w) + temp l w - total l w := by linarith
    have y := mul_pos r z
    have v := mul_lt_of_lt_one_left z q
    refine ⟨by linarith, by linarith, mul_nonneg r.le (by linarith), ?_,
      fun _ => by linarith, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr q.le) s, mul_nonneg r.le a]
    · intro len
      have t := p (by simpa using len)
      nlinarith [mul_pos (sub_pos.mpr q) t, mul_nonneg r.le a]

theorem bias {e : Stage} {l : List Stage} {w : ℝ} (hl : heating (e::l) w)
    (len : 2 ≤ l.length) :
    coeff e w (temp l w) (total l w) < last (e::l) w := by
  obtain ⟨ok,g,h⟩ := hl
  have b := (bounds ok).2.2.2.2.2 len
  have ident : last (e::l) w = coeff e w (temp l w) (last l w) := by
    rw [measured _ _ _ _ (sub_pos.mpr g).ne']
    simp only [last, temp, add_sub_cancel_left]
  rw [ident]
  unfold coeff
  exact mul_lt_mul_of_pos_left (by linarith) (div_pos (by norm_num) (by linarith))

/-! ## Three exchangers with constant hot temperatures

`model_fixed_hot`, `A3`, `B3` and `counterexample_three` were written by the AI
referee and checked line by line by the AI session that built this page.
`feasibleHot`, `interior_three` and the three identities at the end were written
by that session. -/

-- The same rise formula when the hot stream keeps its inlet temperature.
theorem model_fixed_hot (e : Stage) (w t k d : ℝ) (hw : 0 < w)
    (hk : 0 < k) (hc : e.c = 2/k) :
    w*d = k*((e.H-(t+d))+(e.H-t))/2 ↔ d = rise e w t := by
  unfold rise
  rw [eq_div_iff (posD e hw).ne']
  unfold D
  rw [hc]
  field_simp
  constructor <;> intro h <;> linarith

def A3 := [unitStage 16, unitStage 16, unitStage 16]
def B3 := [unitStage 84]

theorem counterexample_three :
    printed A3 1 = 21 ∧ printed B3 1 = 21 ∧
    HasDerivAt (fun x => cost A3 (1+x) + cost B3 (1-x)) 1 0 := by
  have a : score A3 1 = 19 := by
    norm_num [score, total, coeff, temp, rise, D, A3, unitStage]
  have b : score B3 1 = 21 := by
    norm_num [score, total, coeff, temp, rise, D, B3, unitStage]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [printed, last, temp, rise, D, A3, unitStage]
  · norm_num [printed, last, temp, rise, D, B3, unitStage]
  · have ha := (branch A3 (show (0:ℝ) < 1+0 by norm_num)).2.comp 0
      ((hasDerivAt_id' (0:ℝ)).const_add 1)
    have hb := (branch B3 (show (0:ℝ) < 1-0 by norm_num)).2.comp 0
      ((hasDerivAt_id' (0:ℝ)).const_sub 1)
    convert ha.add hb using 1 <;> try rfl
    norm_num [a,b]

-- Positive terminal differences when hot outlet = hot inlet.
def feasibleHot : List Stage → ℝ → Prop
  | [], _ => True
  | e::l, w => feasibleHot l w ∧ temp (e::l) w < e.H ∧ temp l w < e.H

theorem interior_three (x : ℝ) (lo : -(2/3) < x) (hi : x < 2/3) :
    feasibleHot A3 (1+x) ∧ feasibleHot B3 (1-x) := by
  have u : (1:ℝ)/3 < 1+x := by linarith
  have v : (1:ℝ)/3 < 1-x := by linarith
  have a : feasible [] (1+x) ∧ temp [] (1+x) < 16 := by norm_num [feasible,temp]
  have b : feasible [] (1-x) ∧ temp [] (1-x) < 84 := by norm_num [feasible,temp]
  have a1 := step u a
  have a2 := step u a1
  have a3 := step u a2
  have b1 := step v b
  exact ⟨⟨⟨⟨trivial, a1.2, a.2⟩, a2.2, a1.2⟩, a3.2, a2.2⟩, ⟨trivial, b1.2, b.2⟩⟩

/-! x, y, z are the shifted cold outlets, h, k, l the shifted hot inlets. -/

/-- Corrected third term, with the sum of both earlier terms subtracted. -/
def third (x y z h k l : ℝ) :=
  (z-y)*(z+y-(x^2/h + (y-x)*(y+x-x^2/h)/(k-x)))/(l-y)

/-- The closed formula for three exchangers on p. 15 of WO 2013/164472 is the
sum of the three corrected terms. -/
theorem patent_three (x y z h k l : ℝ) (hh : h ≠ 0) (hk : k-x ≠ 0) (hl : l-y ≠ 0) :
    (x^2*(y*l-z*y+h*l-k*l+z*k-h*z) + y^2*h*(z-x-l+k) + z^2*h*(x-k)) /
      (h*(x*l+k*y-k*l-x*y))
    = x^2/h + (y-x)*(y+x-x^2/h)/(k-x) + third x y z h k l := by
  have e : h*(x*l+k*y-k*l-x*y) = -(h*(k-x)*(l-y)) := by ring
  rw [e]
  unfold third
  field_simp
  ring

/-- The first line of (A.12) is the corrected third term. -/
theorem a12_first (x y z h k l : ℝ) (hh : h ≠ 0) (hk : k-x ≠ 0) (hl : l-y ≠ 0) :
    (-x^2*y*h+x^2*y*k+x^2*z*h-x^2*z*k-x^2*y^2+z^2*h*k+x*y^2*h-y^2*h*k
      -x*z^2*h+x^2*y*z-y^2*z*h+y^3*h) / (h*(-y*k+k*l+x*y-x*l))
    = third x y z h k l := by
  have e : h*(-y*k+k*l+x*y-x*l) = h*(k-x)*(l-y) := by ring
  rw [e]
  unfold third
  field_simp
  ring

/-- The second line of (A.12) exceeds it by exactly this amount. -/
theorem a12_second (x y z h k l : ℝ) (hh : h ≠ 0) (hk : k-x ≠ 0) (hl : l-y ≠ 0) :
    (z-y)*(z+y-(y-x)*(y+x-x^2/h)/(k-x))/(l-y) - third x y z h k l
    = (z-y)*x^2/((l-y)*h) := by
  unfold third
  field_simp
  ring

#print axioms interior
#print axioms bias
#print axioms model
#print axioms measured
#print axioms branch
#print axioms counterexample
#print axioms model_fixed_hot
#print axioms counterexample_three
#print axioms interior_three
#print axioms patent_three
#print axioms a12_first
#print axioms a12_second
end
end Heat
