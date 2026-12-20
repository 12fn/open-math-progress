import XTable7

namespace Cup

/-- All deep-target exports in the last infinite interval, with no
remaining cups on the stem. -/
theorem deepExports (m c : ℕ) (hc : 725 ≤ c) (hm : c ≤ m+2) : ZP m 1 c := by
  by_cases e : c < 2701
  · exact Rows.cc2701 c hc e m hm
  exact Large.improvedExport _ _ _ (by omega) (by omega) (by omega)

/-- A finite sufficient condition, discharged by Cup.smallGap in All.lean. -/
def SmallGap : Prop :=
  ∀ m c : ℕ, 102 ≤ c → c < 725 → c ≤ m+2 → m ≤ c+1 → Z m 1 c

theorem of_smallGap (gap : SmallGap)
    (h : ℕ) (s : V) (hh : 4 ≤ h) (hs : s.length ≤ h) : Solvable h s := by
  apply of_middle _ h s hh hs
  intro m c hc hm ht _
  by_cases e : c < 725
  · exact gap _ _ hc e hm ht
  exact (deepExports _ _ (by omega) hm).weaken

/-- Alternatively, it suffices to solve a finite rectangle of targets. -/
theorem of_targets
    (a : ∀ t h : ℕ, 101 ≤ t → t ≤ 723 → t ≤ h → h < 5307 → A h t)
    (h : ℕ) (s : V) (hh : 4 ≤ h) (hs : s.length ≤ h) : Solvable h s := by
  apply of_exports (D := 723) (by decide) _ _ h s hh hs
  · intro t ht m hm hu
    by_cases e : t ≤ 100
    · exact deps101 t (by omega) (by omega) m hm hu
    by_cases f : 5307 ≤ m
    · exact largeDepth m t f hu
    exact a _ _ (by omega) ht hu (by omega)
  · exact fun m c hc hm => (deepExports m c hc hm).weaken

end Cup
