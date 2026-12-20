import VeryTall
import Seven

namespace Cup.Rows

def Flat (w : ℕ) : Prop := ∃ L, L ≤ 26 ∧ Band w 3 L
def FlatRange : Prop := ∀ w, 746 ≤ w → w < 3621 → Flat w

theorem climb (hb : FlatRange) {m c : ℕ} (k : ℕ)
    (hm : 22 ≤ m) (hc : 725 ≤ c) (he : m+4*k+c < 3621)
    (h : ZP m 1 c) : ZP (m+4*k) 1 c := by
  induction k with
  | zero => simpa
  | succ k ih =>
    obtain ⟨L,hl,r⟩ := hb (m+4*(k+1)+c) (by omega) he
    have e : m+4*(k+1)-3-1 = m+4*k := by omega
    exact ZP.shave (e.symm ▸ ih (by omega)) (by omega) (by omega) r

def DeepCol (c : ℕ) : Prop := ∀ m, c ≤ m+2 → ZP m 1 c

theorem makeCol {b c : ℕ}
    (hs : 72 ≤ b+c) (ht : c+4 ≤ 3*b) (hu : b+2 ≤ c)
    (x0 : ZP b 1 c) (x1 : ZP (b+1) 1 c) (x2 : ZP (b+2) 1 c) (x3 : ZP (b+3) 1 c) :
    DeepCol c := by
  have hx : ∀ m, b ≤ m → ZP m 1 c := by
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
      · obtain ⟨l,hb',hl⟩ := shortBands (m+c) (by omega)
        exact ZP.shave (ih (m-3-1) (by omega) (by omega)) (by omega) (by omega) hb'
  exact fun m hm => hx m (by omega)

end Cup.Rows
