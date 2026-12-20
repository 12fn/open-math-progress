import Columns
import Medium

namespace Cup

/-- Only a finite set of four adjacent exports per column remains.
Some of the last column's entries already have large weight. -/
def Middle : Prop :=
  ∀ m c : ℕ, 102 ≤ c → c ≤ m+2 → m ≤ c+1 → m+c < 5400 → Z m 1 c

theorem of_middle (mid : Middle) (h : ℕ) (s : V) (hh : 4 ≤ h) (hs : s.length ≤ h) :
    Solvable h s := by
  apply of_exports (D := 100) (by decide)
    (fun t ht => deps101 t (Nat.zero_le t) (by omega)) _ h s hh hs
  intro m c hc hm
  have step : ∀ a : ℕ, c ≤ a+2 → a ≤ c+1 → Z a 1 c := by
    intro a ha hb
    by_cases hw : a+c < 5400
    · exact mid a c hc ha hb hw
    exact (Large.improvedExport _ _ _ (by omega) (by omega) (by omega)).weaken
  exact extendColumn shortBands (b := c-2) (by omega) (by omega)
    (step _ (by omega) (by omega)) (step _ (by omega) (by omega))
    (step _ (by omega) (by omega)) (step _ (by omega) (by omega)) m (by omega)

/-- Unbounded target depth with a restriction on the distance above the leaves. -/
theorem high (h : ℕ) (s : V) (hs : s.length + 5198 ≤ h) : Solvable h s := by
  suffices ∀ t m : ℕ, t + 5198 ≤ m → A m t from (this _ _ hs).any s rfl
  intro t
  induction t with
  | zero =>
    intro m hm
    exact depth0 m (by omega) (by omega)
  | succ t ih =>
    intro m hm
    by_cases ht : t+1 ≤ 100
    · exact deps101 _ (by omega) (by omega) m (by omega) (by omega)
    cases m with
    | zero => omega
    | succ m =>
      exact (ih m (by omega)).next
        (Large.improvedExport _ _ _ (by omega) (by omega) (by omega)).weaken

end Cup
