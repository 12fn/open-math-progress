import GraphGame
import LowTable4

namespace Cup

/-- Every height in the remaining 623 columns. -/
theorem middleExports (m c : ℕ) (hc : 102 ≤ c) (he : c < 725) (hm : c ≤ m+2) :
    Z m 1 c := Rows.lc725 c hc he m hm

theorem smallGap : SmallGap := fun m c hc he hm _ => middleExports m c hc he hm

theorem allExports (m c : ℕ) (hc : 102 ≤ c) (hm : c ≤ m+2) : Z m 1 c := by
  by_cases e : c < 725
  · exact middleExports m c hc e hm
  exact (deepExports m c (by omega) hm).weaken

/-- Veselovac Conjecture 5.1 and Fay–Hurlbert–Tennant Conjecture 30,
for the complete binary tree of height at least four. -/
theorem allTargets (h : ℕ) (s : V) (hh : 4 ≤ h) (hs : s.length ≤ h) :
    Solvable h s :=
  of_exports (D := 100) (by decide +kernel)
    (fun t ht => deps101 t (Nat.zero_le _) (by omega)) allExports h s hh hs

/-- All vertices of the actual finite graph, using SimpleGraph.dist. -/
theorem stackable (h : ℕ) (hh : 4 ≤ h) : Game.Stackable (treeGraph h) :=
  fun s => Solvable.graph s (allTargets h s.val hh s.property)

end Cup
