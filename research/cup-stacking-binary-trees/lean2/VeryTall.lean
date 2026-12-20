import Deliver
namespace Cup

theorem largeDepth (h t : ℕ) (hh : 5307 ≤ h) (ht : t ≤ h) : A h t := by
  induction h,hh using Nat.le_induction generalizing t with
  | base =>
    by_cases e : t ≤ 100
    · exact deps101 t (by omega) (by omega) _ (by omega) ht
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    exact Large.relay (m := 5306) (by omega) (by decide) (by omega) (by omega)
  | succ h hh ih =>
    by_cases e : t ≤ 100
    · exact deps101 t (by omega) (by omega) _ (by omega) ht
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    exact (ih t (by omega)).next
      (Large.improvedExport _ _ _ (by omega) (by omega) (by omega)).weaken

/-- All vertices, including all leaves, for all sufficiently tall trees. -/
theorem veryTall (h : ℕ) (s : V) (hh : 5307 ≤ h) (hs : s.length ≤ h) : Solvable h s :=
  (largeDepth h _ hh hs).any s rfl

theorem deep (h : ℕ) (s : V) (hh : 2746 ≤ h) (hs : s.length ≤ h)
    (hw : 5408 ≤ h+s.length) : Solvable h s := by
  by_cases e : 5307 ≤ h
  · exact veryTall h s e hs
  have goal : ∀ t, t ≤ h → 5408 ≤ h+t → A h t := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro t ht hw'
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    exact Large.relay (by omega) (by omega) (by omega) (by omega)
  exact (goal _ hs hw).any s rfl

/-- This separate relay argument leaves only finitely many target instances. -/
theorem outside (h : ℕ) (s : V) (hh : 4 ≤ h) (hs : s.length ≤ h)
    (range : s.length ≤ 100 ∨ 5307 ≤ h) : Solvable h s :=
  range.elim (bounded h s hh hs) (fun he => veryTall h s he hs)

end Cup
#print axioms Cup.veryTall
#print axioms Cup.outside
