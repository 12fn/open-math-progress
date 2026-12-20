import Descent

namespace Cup

def ShortBand (w : ℕ) : Prop := ∃ l, Band w 3 l ∧ 4*l ≤ w+16
def Targets (t : ℕ) : Prop := ∀ h, 4 ≤ h → t ≤ h → A h t

/-- Four consecutive exports suffice when the four-layer conversions fit. -/
theorem extendColumn (hb : ∀ w, 76 ≤ w → ShortBand w) {b c : ℕ}
    (hs : 72 ≤ b+c) (ht : c+4 ≤ 3*b)
    (x0 : Z b 1 c) (x1 : Z (b+1) 1 c) (x2 : Z (b+2) 1 c) (x3 : Z (b+3) 1 c) :
    ∀ m, b ≤ m → Z m 1 c := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases e : m < b+4
    · rcases show m = b ∨ m = b+1 ∨ m = b+2 ∨ m = b+3 by omega with rfl|rfl|rfl|rfl
      · exact x0
      · exact x1
      · exact x2
      · exact x3
    · obtain ⟨l,hb',hl⟩ := hb (m+c) (by omega)
      exact Z.shave (ih (m-3-1) (by omega) (by omega)) (by omega) (by omega) hb'

theorem closeColumnWith (hb : ∀ w, 76 ≤ w → ShortBand w) {t b : ℕ}
    (prev : Targets t) (hs : 72 ≤ b+(t+2)) (ht : t+2+4 ≤ 3*b)
    (prior : ∀ h, max (t+1) 4 ≤ h → h < b+1 → A h (t+1))
    (x0 : Z b 1 (t+2)) (x1 : Z (b+1) 1 (t+2)) (x2 : Z (b+2) 1 (t+2)) (x3 : Z (b+3) 1 (t+2)) :
    Targets (t+1) := by
  intro h hh hu
  by_cases e : h < b+1
  · exact prior h (by omega) e
  · cases h with
    | zero => omega
    | succ m => exact (prev m (by omega) (by omega)).next (extendColumn hb hs ht x0 x1 x2 x3 m (by omega))

/-- A sufficient condition for the remaining depths. -/
theorem of_exports {D : ℕ} (d : 4 ≤ D)
    (a : ∀ t, t ≤ D → Targets t)
    (exports : ∀ m c, D+2 ≤ c → c ≤ m+2 → Z m 1 c)
    (h : ℕ) (s : V) (hh : 4 ≤ h) (hs : s.length ≤ h) : Solvable h s := by
  have all : ∀ t, Targets t := by
    intro t
    induction t with
    | zero => exact a 0 (by omega)
    | succ t ih =>
      by_cases ht : t+1 ≤ D
      · exact a _ ht
      · intro m hm hu
        cases m with
        | zero => omega
        | succ m => exact (ih m (by omega) (by omega)).next (exports m (t+2) (by omega) (by omega))
  exact (all _ h hh hs).any s rfl

end Cup
