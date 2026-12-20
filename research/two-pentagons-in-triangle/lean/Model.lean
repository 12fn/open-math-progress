import Field
namespace Pent
def X : P := ⟨0,1,0,0⟩
def a : P := ⟨-8,-11,2,3⟩
def b : P := ⟨4,0,-1,0⟩
def c : P := ⟨-7,-4,2,1⟩
def cut : P := ⟨1,-6,-1,2⟩
def atCut : P := ⟨-4,10,2,-3⟩
def side : P := ⟨15,8,-4,-2⟩
def tenK : P := ⟨-4,7,3,-1⟩

inductive Sector | s0 | s1 | s2
inductive Idx | v0 | v1 | v2 | v3 | v4
inductive Role | A | B
inductive Zone | L | H
open Sector Idx Role Zone
abbrev V := P × P × P

def row0 : Idx → V
  | v0 => (a, num 1-a, num 0)
  | v1 => (b, num 1-times 2 b, b)
  | v2 => (num 0, num 1-a, a)
  | v3 => (c, num 0, num 1-c)
  | v4 => (num 1-c, num 0, c)
def row1 : Idx → V
  | v0 => (num 1-a, a, num 0)
  | v1 => (num 0, num 1-c, c)
  | v2 => (num 0, c, num 1-c)
  | v3 => (num 1-a, num 0, a)
  | v4 => (num 1-times 2 b, b, b)
def row2 : Idx → V
  | v0 => (c, num 1-c, num 0)
  | v1 => (num 0, a, num 1-a)
  | v2 => (b, b, num 1-times 2 b)
  | v3 => (a, num 0, num 1-a)
  | v4 => (num 1-c, c, num 0)
def row3 : Idx → V
  | v0 => row0 v1
  | v1 => row0 v2
  | v2 => row0 v3
  | v3 => row0 v4
  | v4 => row0 v0

def start : Sector → Idx → V
  | s0 => row0 | s1 => row1 | s2 => row2
def finish : Sector → Idx → V
  | s0 => row1 | s1 => row2 | s2 => row3

def left : Zone → P | L => num 0 | H => cut
def right : Zone → P | L => cut | H => num 1
def floorL : Zone → P | L => num 100 | H => times 100 atCut
def floorR : Zone → P | L => times 100 atCut | H => num 55

noncomputable section
def K (q : ℝ) := ev q tenK / 10
def mix (w x y : ℝ) := (1-w)*x+w*y
def sq (q z : ℝ) := 1-(4-q^2)*z*(1-z)
def d (q z : ℝ) := Real.sqrt (sq q z)
def unit (z : ℝ) := 0 ≤ z ∧ z ≤ 1
def proj (q : ℝ) (p : Role) (t : ℝ) (v : V) :=
  match p with
  | A => ev q v.2.2 + t * ev q v.2.1
  | B => ev q v.1 + (1-t) * ev q v.2.1

def score (q : ℝ) (p : Role) (s : Sector) (z t : ℝ) (i : Idx) :=
  mix z (proj q p t (start s i)) (proj q p t (finish s i))

/-- A bound on the cost of the full-scale copy. -/
def Costs (q : ℝ) (p : Role) (s : Sector) (z t m : ℝ) :=
  ∀ i, score q p s z t i ≤ m

/-- Normalized separator coordinates. The lower cost per side goes first. -/
def Feasible (q total : ℝ) : Prop :=
  ∃ (s u : Sector) (z w t x y p r : ℝ),
    unit z ∧ unit w ∧ unit t ∧ 0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1 ∧
    Costs q A s z t p ∧ Costs q B u w t r ∧
    p*d q w ≤ r*d q z ∧ x*p+y*r ≤ 1 ∧
    total = ev q side * (x*d q z+y*d q w)

def target (q : ℝ) := (-38-11*q+11*q^2+3*q^3)/10
def bound (p : Role) (k h R : ℝ) :=
  match p with
  | A => 1+(h-k)*R
  | B => h*R

variable {q : ℝ}
theorem Root.params (h : Root q) :
    0 < ev q cut ∧ ev q cut < 1 ∧ 0 < ev q atCut ∧ 0 < ev q side ∧ 1 < K q := by
  have aux (p : P) (hp : ok (times 100 p - num 1) = true) : 0 < ev q p := by
    have t := h.sound _ hp
    norm_num at t
    linarith
  have t := aux (num 1-cut) (by decide +kernel)
  have k := aux (tenK-num 10) (by decide +kernel)
  norm_num at t k
  exact ⟨aux cut (by decide +kernel), by linarith, aux atCut (by decide +kernel),
    aux side (by decide +kernel), by unfold K; linarith⟩

theorem Root.qpos (h : Root q) : 0 < q := by
  have := h.lo
  unfold bot at this
  linarith

theorem Root.sqpos (h : Root q) (z : ℝ) : 0 < sq q z := by
  have hq : 0 < q^2 := sq_pos_of_pos h.qpos
  have h2 : q < 2 := by have := h.hi; unfold top at this; linarith
  have hh : 0 < 4-q^2 := by nlinarith [h.qpos]
  unfold sq
  nlinarith [mul_nonneg hh.le (sq_nonneg (1-2*z))]

theorem Root.dpos (h : Root q) (z : ℝ) : 0 < d q z := Real.sqrt_pos.2 (h.sqpos z)

theorem Root.dle (h : Root q) {z : ℝ} (hz : unit z) : d q z ≤ 1 := by
  apply Real.sqrt_le_iff.mpr
  have h2 : q < 2 := by have := h.hi; unfold top at this; linarith
  have hh : 0 < 4-q^2 := by nlinarith [h.qpos]
  unfold sq
  exact ⟨by norm_num, by nlinarith [mul_nonneg (mul_nonneg hh.le hz.1) (sub_nonneg.mpr hz.2)]⟩

end
end Pent
