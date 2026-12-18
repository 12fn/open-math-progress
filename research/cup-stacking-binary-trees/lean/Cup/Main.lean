/-
Theorem A: the root of the complete binary tree `T_h` is a solvable target for every `h ≥ 3`
(root case of Conjecture 5.1 of Veselovac's thesis / Conjecture 30 of Fay-Hurlbert-Tennant).
-/
import Cup.Data.Chain
import Cup.Data.GoodBase
import Cup.StepArith
import Cup.StepArithNum
import Cup.NotTwo
import Cup.Graph

namespace Cup

/-- Theorem 7.2 (Step Theorem). -/
theorem stepTheorem (h : ℕ) (hh : 2008 ≤ h) (hprev : ∀ v : ℕ, 1000 ≤ v → v < h → GoodState v) : GoodState h :=
  step_theorem stepArith h hh hprev

/-- Corollary 7.3: for every `v ≥ 1000` there is a good state of weight `v`. -/
theorem goodState_all : ∀ v : ℕ, 1000 ≤ v → GoodState v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases h : v ≤ 2007
    · exact good_base v hv h
    · exact stepTheorem v (by omega) (fun w hw1 hw2 => ih w hw2 hw1)

/-- **Theorem A.** The root of `T_h` is solvable for every `h ≥ 3`. -/
theorem theoremA : TheoremA := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro h3
    by_cases hh : h ≤ 2020
    · exact root_range h h3 hh
    · obtain ⟨l, n, hs, hg⟩ := goodState_all h (by omega)
      exact hs.shave (by have := hg.1; omega) (ih (h - 4) (by omega) (by omega))

/-- Theorem A, spelled out. -/
theorem root_solvable (h : ℕ) (h3 : 3 ≤ h) :
    Reach h (fun p => if p.length ≤ h then 1 else 0) (fun p => if p = [] then 2 ^ (h + 1) - 1 else 0) :=
  (theoremA h h3).2

/-- The complete picture for the root: solvable iff `h ≠ 2`. -/
theorem root_solvable_iff (h : ℕ) : Solvable h [] ↔ h ≠ 2 := by
  constructor
  · rintro hs rfl
    exact not_solvable_two hs
  · intro h2
    have hc : h = 0 ∨ h = 1 ∨ 3 ≤ h := by omega
    rcases hc with rfl | rfl | h3
    · exact solvable_zero
    · exact solvable_1
    · exact theoremA h h3

end Cup

#print axioms Cup.theoremA
#print axioms Cup.root_solvable
#print axioms Cup.root_solvable_iff
#print axioms Cup.goodState_all
#print axioms Cup.stepTheorem
#print axioms Cup.step_theorem
#print axioms Cup.stepArith
#print axioms Cup.rounding
#print axioms Cup.N1_holds
#print axioms Cup.N2_holds
#print axioms Cup.N3_holds
#print axioms Cup.N4_holds
#print axioms Cup.N5_holds
#print axioms Cup.N6_holds
#print axioms Cup.N7_holds
#print axioms Cup.WF_holds
#print axioms Cup.mix_lemma
#print axioms Cup.mix_sound
#print axioms Cup.IsState.shave
#print axioms Cup.IsState.mass
#print axioms Cup.St.shave
#print axioms Cup.St.steps
#print axioms Cup.St.mix
#print axioms Cup.shaveRun_sound
#print axioms Cup.checkShave_sound
#print axioms Cup.checkState_sound
#print axioms Cup.checkDirect_sound
#print axioms Cup.Reach.addAt
#print axioms Cup.root_range
#print axioms Cup.good_base
#print axioms Cup.solvable_zero
#print axioms Cup.solvable_1
#print axioms Cup.solvable_3
#print axioms Cup.solvable_4
#print axioms Cup.solvable_5
#print axioms Cup.solvable_6
#print axioms Cup.solvable_7
#print axioms Cup.not_solvable_two
#print axioms Cup.treeGraph_dist
#print axioms Cup.treeGraph_connected
#print axioms Cup.card_TV
