import Finite
import Mathlib.Tactic.FinCases

noncomputable section
namespace Cube

abbrev E := Fin 4 → ℝ

def LP (u : U) (p : E) : ℝ :=
  ![p 0,1-p 0,p 1,1-p 1,p 2,1-p 2,p 3,1-p 3,
    p 1-p 2+p 3,1-p 1+p 2-p 3,1+p 0+p 2-p 3,1-p 0-p 2+p 3] u

def LQ (u : U) (p : E) : ℝ :=
  ![p 0,1-p 0,p 1,1-p 1,p 2,1-p 2,p 3,1-p 3,
    p 0+2*p 1+p 2,2-p 0-2*p 1-p 2,p 0+p 2+p 3-1,2-p 0-p 2-p 3] u

def VP : I → E :=
  ![![0,0,0,0], ![0,0,0,1], ![0,0,1,1], ![0,1,0,0],
    ![0,1,1,0], ![0,1,1,1], ![1,0,0,0], ![1,0,0,1],
    ![1,0,1,1], ![1,1,0,0], ![1,1,1,1]]

def VQ : I → E :=
  ![![0,0,1,0], ![0,0,0,1], ![0,0,1,1], ![1,0,0,0],
    ![1,0,1,0], ![1,0,0,1], ![0,1/2,1,0], ![0,1,0,1],
    ![0,1/2,1,1], ![1,1/2,0,0], ![1,1/2,0,1]]

set_option maxHeartbeats 3000000
set_option Elab.async false

theorem checkP (i : I) : ∀ u, 0 ≤ LP u (VP i) ∧ (RP u i ↔ LP u (VP i) = 0) := by
  fin_cases i <;> norm_num [U, Fin.forall_fin_succ, LP, VP, Matrix.cons_val_two, Matrix.cons_val_three] <;> decide +kernel

theorem checkQ (i : I) : ∀ u, 0 ≤ LQ u (VQ i) ∧ (RQ u i ↔ LQ u (VQ i) = 0) := by
  fin_cases i <;> norm_num [U, Fin.forall_fin_succ, LQ, VQ, Matrix.cons_val_two, Matrix.cons_val_three] <;> decide +kernel

theorem linP (u : U) : LinearOnLines (LP u) := by
  intro t x y
  fin_cases u <;> simp [LP, mix] <;> ring

theorem linQ (u : U) : LinearOnLines (LQ u) := by
  intro t x y
  fin_cases u <;> simp [LQ, mix] <;> ring

theorem bddP (x y : E) (h : x ≠ y) : ∃ u, LP u x < LP u y := by
  by_contra! H
  apply h
  funext i
  simp [Fin.forall_fin_succ, LP, U] at H
  fin_cases i <;> simp <;> linarith

theorem bddQ (x y : E) (h : x ≠ y) : ∃ u, LQ u x < LQ u y := by
  by_contra! H
  apply h
  funext i
  simp [Fin.forall_fin_succ, LQ, U] at H
  fin_cases i <;> simp <;> linarith
