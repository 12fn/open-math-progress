import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic


/-! P indexes pairs. In I the Bool selects either a coordinate (false is horizontal)
or a member of a pair (false is positive). The functions res, jac and defect are
homogenized to degrees 4, 7 and 8 for evaluation with integer arguments. -/
namespace Half
abbrev P := Fin 7
abbrev I := P × Bool
abbrev V := I → ℝ
abbrev Mat (R : Type) := I → I → R

section
variable {R : Type} [CommRing R]

def total (f : I → R) : R :=
  f (0,false) + f (0,true) + f (1,false) + f (1,true) +
  f (2,false) + f (2,true) + f (3,false) + f (3,true) +
  f (4,false) + f (4,true) + f (5,false) + f (5,true) +
  f (6,false) + f (6,true)

theorem total_eq (f : I → R) : total f = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  simp [total, P, Fin.sum_univ_succ]
  ring

def sg (b : Bool) : R := if b then -1 else 1
def d (x : I → R) (a : P) (j : I) (u : Bool) :=
  x (a,u) - sg j.2 * x (j.1,u)

def sq (x : I → R) (a : P) (j : I) :=
  d x a j false ^ 2 + d x a j true ^ 2

def rad (x : I → R) (a : P) := x (a,false)^2 + x (a,true)^2

def penalty (i : I) : R := if i = (0,true) then 2 else 1

def inc (a : P) (j : I) (b : P) : R :=
  (if a = b then 1 else 0) - sg j.2 * (if j.1 = b then 1 else 0)

def res (s : R) (x : I → R) (t : P → I → R) (i : I) :=
  penalty i * x i * s^3 -
  total fun j ↦ d x i.1 j i.2 * t i.1 j ^ 3

def coef (s : R) (x : I → R) (t : P → I → R) (i j : I) (v : Bool) :=
  (if i.2 = v then t i.1 j ^ 3 * s^4 else 0) -
  3 * d x i.1 j i.2 * d x i.1 j v * t i.1 j ^ 5

def jac (s : R) (x : I → R) (t : P → I → R) (i k : I) :=
  (if i = k then penalty i * s^7 else 0) -
  total fun j ↦ inc i.1 j k.1 * coef s x t i j k.2

def defect (s : R) (b m : Mat R) (i k : I) :=
  (if i = k then s^8 else 0) - total fun j ↦ b i j * m j k

end

def S : ℤ := 10^40

def testPair (p : I → ℤ) (w : P → I → ℤ) (a : P) (j : I) : Prop :=
  if j = (a,false) then w a j = 0 else
    0 < w a j ∧ w a j ≤ 2*S ∧ S^2 ≤ 2*sq p a j ∧
    (sq p a j * w a j ^ 2 - S^4).natAbs * 10^34 ≤ (S^4).natAbs

def testPoint (p : I → ℤ) (w : P → I → ℤ) (i : I) : Prop :=
  (p i).natAbs ≤ (3*S).natAbs ∧ S^2 < 10 * rad p i.1 ∧
  (res S p w i).natAbs * 10^34 ≤ (S^4).natAbs

def testGap (p : I → ℤ) (a b : P) : Prop :=
  a = b ∨ (S^2).natAbs < (rad p a - rad p b).natAbs * 100

def testFrame (p : I → ℤ) : Prop :=
  p (0,true) = 0 ∧ S < 2*p (0,false) ∧ S < 2*p (1,false) ∧ S < 2*p (1,true)

def testMat (p : I → ℤ) (w : P → I → ℤ) (b : Mat ℤ) (i k : I) : Prop :=
  (b i k).natAbs ≤ (3*S).natAbs ∧
  (defect S b (jac S p w) i k).natAbs * 10^6 ≤ (S^8).natAbs

end Half
