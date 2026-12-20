import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Coordinates, rank predicate, rotations and the six-term decomposition. -/
noncomputable section
namespace Pentagon

abbrev Bit := Bool
abbrev Pair := Bit × Bit
abbrev Col := Fin 5
abbrev Arr := Bit → Bit → Bit → Bit → Bit → ℂ
abbrev Ket := {u : Bit → ℂ // u ≠ 0}

def sign (a b : Bit) : ℂ := if a && b then -1 else 1

def ring5 (a b c d e : Bit) : ℂ :=
  sign a b * sign b c * sign c d * sign d e * sign e a

structure Term where
  w : ℂ
  A : Ket
  B : Ket
  C : Ket
  D : Ket
  E : Ket

def Term.eval (t : Term) (a b c d e : Bit) : ℂ :=
  t.w * t.A.val a * t.B.val b * t.C.val c * t.D.val d * t.E.val e

def Represents {n : ℕ} (F : Fin n → Term) (T : Arr) : Prop :=
  ∀ a b c d e, (∑ i, (F i).eval a b c d e) = T a b c d e

def AtMost (T : Arr) (n : ℕ) : Prop := ∃ F : Fin n → Term, Represents F T

def Exact (T : Arr) (n : ℕ) : Prop := AtMost T n ∧ ∀ m, AtMost T m → n ≤ m

def Term.rotate (t : Term) : Term := ⟨t.w, t.B, t.C, t.D, t.E, t.A⟩

theorem rotate {F : Col → Term} (h : Represents F ring5) :
    Represents (fun i => (F i).rotate) ring5 := by
  intro a b c d e
  calc
    _ = ∑ i, (F i).eval e a b c d := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Term.rotate, Term.eval]
      ring
    _ = _ := by rw [h]; unfold ring5; ring

def Z (x : Bit) : Ket := ⟨fun y => if y = x then 1 else 0, by
  intro h
  simpa using congrFun h x⟩

def X (x : Bit) : Ket := ⟨sign x, by
  intro h
  simpa [sign] using congrFun h false⟩

theorem mono {n m : ℕ} {T : Arr} (h : AtMost T n) (hnm : n ≤ m) : AtMost T m := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    obtain ⟨F, hF⟩ := ih
    let z := Z false
    let t : Term := ⟨0, z, z, z, z, z⟩
    refine ⟨Fin.cases t F, ?_⟩
    intro a b c d e
    rw [Fin.sum_univ_succ]
    change t.eval a b c d e + (∑ i, (F i).eval a b c d e) = _
    rw [hF]
    simp [Term.eval, t]

def linePart (b d : Bit) : Term :=
  ⟨1, X b, Z b, X (b != d), Z d, X (!d)⟩

def endPart (c : Bit) : Term :=
  ⟨2, Z false, X c, Z c, X (!c), Z true⟩

def six (i : Fin 6) : Term :=
  match i.val with
  | 0 => linePart false false
  | 1 => linePart false true
  | 2 => linePart true false
  | 3 => linePart true true
  | 4 => endPart false
  | _ => endPart true

theorem upper : AtMost ring5 6 := by
  refine ⟨six, ?_⟩
  intro a b c d e
  rw [Fin.sum_univ_six]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    norm_num [Term.eval, six, linePart, endPart, sign, Z, X, ring5]

end Pentagon
