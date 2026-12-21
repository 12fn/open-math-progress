import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Set Topology
noncomputable section
namespace Tetra

abbrev Triple (K : Type) := K × K × K
abbrev E := Triple ℝ
abbrev I := Fin 16

def dot {K : Type} [CommRing K] (a b : Triple K) :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

def cross {K : Type} [CommRing K] (a b : Triple K) : Triple K :=
  (a.2.1*b.2.2 - a.2.2*b.2.1, a.2.2*b.1 - a.1*b.2.2, a.1*b.2.1 - a.2.1*b.1)

def det {K : Type} [CommRing K] (a b c : Triple K) := dot a (cross b c)

lemma dot_smul (a b : E) (s : ℝ) : dot a (s • b) = s * dot a b := by
  change a.1*(s*b.1)+a.2.1*(s*b.2.1)+a.2.2*(s*b.2.2) = _
  unfold dot
  ring

lemma dot_add (a b c : E) : dot a (b+c) = dot a b + dot a c := by
  change a.1*(b.1+c.1)+a.2.1*(b.2.1+c.2.1)+a.2.2*(b.2.2+c.2.2) = _
  unfold dot
  ring

lemma solve {a b c : E} (h : det a b c ≠ 0) (r s t : ℝ) :
    ∃ x : E, dot a x = r ∧ dot b x = s ∧ dot c x = t := by
  refine ⟨(det a b c)⁻¹ • (r • cross b c + s • cross c a + t • cross a b), ?_, ?_, ?_⟩
  all_goals
    simp only [dot_smul, dot_add]
    field_simp
    unfold det dot cross
    ring

end Tetra
