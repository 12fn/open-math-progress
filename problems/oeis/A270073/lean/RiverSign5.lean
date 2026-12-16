import RiverCert5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

def aligned (s : State) :=
  (0≤ s.A ∧ 0≤ s.B ∧ 0≤ s.C) ∨ (s.A≤0 ∧ s.B≤0 ∧ s.C≤0)
def ordered (s : State) := s.A≤0 ∧ 0≤ s.C

lemma aligned_step {s : State} (hs : aligned s) (i : Bool) :
    aligned (step s i) ∧ s.B^2≤(step s i).B^2 := by
  cases i <;> simp [step,nextVal,aligned] at hs ⊢ <;>
    constructor
  · omega
  · rcases hs with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;> nlinarith
  · omega
  rcases hs with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;> nlinarith

lemma ordered_step {s : State} (hs : ordered s) (i : Bool) :
    ordered (step s i) ∨ aligned (step s i) := by
  cases i <;> simp [step,nextVal,ordered,aligned] at hs ⊢ <;> omega

lemma run_order {s : State} (hs : ordered s ∨ aligned s) (l : List Bool) :
    ordered (run s l) ∨ aligned (run s l) := by
  induction l generalizing s with
  | nil => exact hs
  | cons i l ih =>
    apply ih
    exact hs.elim (fun h => ordered_step h i) (fun h => .inr (aligned_step h i).1)

lemma aligned_run {s : State} (hs : aligned s) (l : List Bool) :
    s.B^2≤(run s l).B^2 := by
  induction l generalizing s with
  | nil => exact le_refl _
  | cons i l ih => exact (aligned_step hs i).2.trans (ih (aligned_step hs i).1)

end FourSquareRefinement.River
