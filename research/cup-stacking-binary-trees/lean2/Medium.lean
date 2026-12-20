import Large
import Kits
import ExtraUpper

namespace Cup.Large

/-- Split until reaching the level at which the packets are available,
passing at most one exceptional leaf down a single branch. -/
lemma harvestOne {k w s : ℕ} (r : Core w (k+1) s) (hk : 4 ≤ k)
    (aux : ∀ t ≤ k+1, ZP (k-4) t (k+2))
    (m l c d : ℕ) (hm : k+1 ≤ m) (e : m+c=w) (hl : l<c) (hd : Allowed d) :
    Harvest m l c (obj d 0) := by
  induction m,hm using Nat.le_induction generalizing l c d with
  | base =>
    rw [← e] at r
    exact harvest_step hd hl hk r aux
  | succ m hm ih =>
    have g := Harvest.split hl (ih (l+1) (c+1) d (by omega) (by omega) hd)
      (ih 0 (c+1) 0 (by omega) (by omega) (.inl rfl))
    rwa [show obj 0 0 = 0 by simp [obj],add_zero] at g

theorem normal (m l c d : ℕ) (hm : 45 ≤ m) (hl : l < c)
    (hw : 5400 ≤ m+c) (hu : m+c < 2^20) (hd : Allowed d) :
    Harvest m l c (obj d 0) := by
  by_cases a : m+c < 7600
  · exact harvestOne (k := 30) (core31 _ hw a) (by decide) upAll31 _ _ _ _
      (by omega) rfl hl hd
  by_cases b : m+c < 65536
  · exact harvestOne (k := 36) (core37 _ (by omega) b) (by decide) upAll37 _ _ _ _
      (by omega) rfl hl hd
  exact harvestOne (k := 44) (small45 (by omega) hu donor90 donor89).core (by decide)
    upAll45 _ _ _ _ hm rfl hl hd

theorem improvedExport (m l c : ℕ) (hw : 5400 ≤ m+c) (hm : m+c ≤ 4*m)
    (hl : l<c) : ZP m l c := by
  by_cases e : m+c < 65536
  · have q := normal m l c 0 (by omega) hl hw (by omega) (.inl rfl)
    simp only [obj,if_true] at q
    exact q.plus
  exact exportTheorem _ _ _ (by omega) hm hl

end Cup.Large
#print axioms Cup.Large.improvedExport
