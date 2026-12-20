import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Plane
noncomputable section
open Complex
open scoped ComplexConjugate

abbrev V4 := Fin 6 → ℂ
abbrev V5 := Fin 10 → ℂ

def simple4 (u : V4) : Prop :=
  u 0 ≠ 0 ∧ u 0 * u 5 - u 1 * u 4 + u 2 * u 3 = 0

def simple5 (u : V5) : Prop :=
  u 0 ≠ 0 ∧ u 0 * u 7 - u 1 * u 5 + u 2 * u 4 = 0 ∧
  u 0 * u 8 - u 1 * u 6 + u 3 * u 4 = 0 ∧
  u 0 * u 9 - u 2 * u 6 + u 3 * u 5 = 0

def prod4 (u v : V4) : ℂ :=
  conj (u 0) * v 0 + conj (u 5) * v 5 +
  (conj (u 1) * v 1 + conj (u 2) * v 2 + conj (u 3) * v 3 + conj (u 4) * v 4)

def B0 (u v : V5) : ℂ :=
  conj (u 0) * v 0 + conj (u 8) * v 8 + conj (u 9) * v 9

def B1 (u v : V5) : ℂ :=
  conj (u 1) * v 1 + conj (u 2) * v 2 + conj (u 4) * v 4 + conj (u 5) * v 5

def B2 (u v : V5) : ℂ :=
  conj (u 3) * v 3 + conj (u 6) * v 6 + conj (u 7) * v 7

def prod5 (u v : V5) : ℂ := B0 u v + B1 u v + B2 u v

def Code {α V : Type} (simple : V → Prop) (ip : V → V → ℂ)
    (X : α → V) (L d : ℝ) : Prop :=
  (∀ j, simple (X j)) ∧ (∀ j, ip (X j) (X j) = L) ∧
  ∀ j k, j ≠ k → normSq (ip (X j) (X k)) = d^2

def c (s : ℝ) : ℝ := (s-1)/2
def t (s : ℝ) : ℝ := (3-s)/2

def h (a : Fin 3) (s : ℝ) (j k : Fin 4) : ℝ :=
  if j = 0 ∧ k = 0 then (if a = 0 then t s else 1)
  else if j = 0 ∨ k = 0 then (if a = 0 then c s else 0)
  else (if j = k then 1 else 0) + ![(1-s)/6, (2-s)/3, -1/3] a

def BlockOK (B : V5 → V5 → ℂ) (a : Fin 3) (s : ℝ) (Z : Fin 4 → V5) : Prop :=
  ∀ j k, B (Z j) (Z k) = h a s j k

def Model (s : ℝ) (Z : Fin 4 → V5) : Prop :=
  (∀ j, simple5 (Z j)) ∧ BlockOK B0 0 s Z ∧ BlockOK B1 1 s Z ∧ BlockOK B2 2 s Z
end
end Plane
