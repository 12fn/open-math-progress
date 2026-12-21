import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Function Real Filter
open scoped Topology
namespace HillParity

variable {α : Type*}

/-- On the disjoint union of the two linear sections, T is one forward
transfer, S one backward transfer, R the same reverser on each. -/
theorem mixed (T S R : α → α) (rev : Semiconj R T S)
    (back : LeftInverse T S) (x : α) (d : ℕ) :
    R (T^[d] x) = T^[d] ((S^[2])^[d] (R x)) := by
  rw [rev.iterate_right d x, ← iterate_mul, two_mul, iterate_add_apply]
  exact (back.iterate d _).symm

/-- Closure uses identities only at the particular endpoints.
Apply with D = id for odd q, D = Z for even q. -/
theorem close (T R D : α → α) (x : α) (d : ℕ)
    (start : R x = x) (finish : R (T^[d] x) = D (T^[d] x))
    (rev : T^[d] (R (T^[d] x)) = R x)
    (sym : T^[d] (D (T^[d] x)) = D (T^[d] (T^[d] x)))
    (sym' : T^[2*d] (D x) = D (T^[2*d] x))
    (sq : ∀ y, D (D y) = y) :
    (T^[2])^[d] x = D x ∧ IsPeriodicPt (T^[2]) (2*d) x := by
  have h : D (T^[2*d] x) = x := by
    rw [two_mul, iterate_add_apply, ← sym, ← finish, rev, start]
  have half := (sq (T^[2*d] x)).symm.trans (congrArg D h)
  refine ⟨by rw [← iterate_mul, half], ?_⟩
  change (T^[2])^[2*d] x = x
  rw [← iterate_mul, two_mul (2*d), iterate_add_apply, half, sym', h]

/-- On an odd primitive return cycle no translate of the initial point
can equal its distinct Z-image. -/
theorem no_half (P Z : α → α) (x : α)
    (odd : Odd (minimalPeriod P x)) (free : Z x ≠ x) (sq : Z (Z x) = x)
    (k : ℕ) (comm : P^[k] (Z x) = Z (P^[k] x)) : P^[k] x ≠ Z x := by
  intro shift
  have twice : IsPeriodicPt P (2*k) x := by
    change P^[2*k] x = x
    rw [two_mul, iterate_add_apply, shift, comm, shift, sq]
  have dvd := odd.coprime_two_right.dvd_of_dvd_mul_left twice.minimalPeriod_dvd
  have fix : P^[k] x = x := isPeriodicPt_iff_minimalPeriod_dvd.mpr dvd
  exact free (shift.symm.trans fix)

/-- Area of the first three limiting points of the P polygon,
including the invertible horizontal projection [[a,b],[c,d]]. -/
theorem area (a b c d θ : ℝ) (nonsing : a*d-b*c ≠ 0)
    (pos : 0 < θ) (small : θ < π) :
    let x := fun t => a*cos t+b*sin t
    let y := fun t => c*cos t+d*sin t
    (x θ - x 0)*(y (2*θ)-y 0)-(y θ-y 0)*(x (2*θ)-x 0) ≠ 0 := by
  dsimp only
  have hs := sin_pos_of_pos_of_lt_pi pos small
  have hc : cos θ < 1 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 by rfl) small.le pos
    simpa using h
  have ne : (a*d-b*c) * (2*sin θ*(1-cos θ)) ≠ 0 :=
    mul_ne_zero nonsing (by have : 0 < 1-cos θ := sub_pos.mpr hc; positivity)
  convert ne using 2
  rw [sin_zero, cos_zero, sin_two_mul, cos_two_mul]
  ring

end HillParity
#print axioms HillParity.mixed
#print axioms HillParity.close
#print axioms HillParity.no_half
#print axioms HillParity.area
