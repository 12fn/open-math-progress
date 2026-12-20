import Reduction
import Flex

namespace Cup.Rows

def LowFlat : Prop := ∀ w, 190 ≤ w → w < 746 → Flat w

/-- The four-layer bands on either side of 746 overlap at a common
bound on their starting heights. -/
theorem span (hb : LowFlat) {m c : ℕ} (k : ℕ)
    (hm : 22 ≤ m) (hc : 190 ≤ m+4+c) (he : m+4*k+c < 3621)
    (h : Z m 1 c) : Z (m+4*k) 1 c := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have b : Flat (m+4*(k+1)+c) := by
      by_cases e : m+4*(k+1)+c < 746
      · exact hb _ (by omega) e
      exact bAll _ (by omega) he
    obtain ⟨L,hl,r⟩ := b
    have e : m+4*(k+1)-3-1 = m+4*k := by omega
    exact Z.shave (e.symm ▸ ih (by omega)) (by omega) (by omega) r

def LowCol (c : ℕ) : Prop := ∀ m, c ≤ m+2 → Z m 1 c

theorem coverCol {b c : ℕ} (hs : 72 ≤ b+c) (ht : c+4 ≤ 3*b) (hu : b+2 ≤ c)
    (x0 : Z b 1 c) (x1 : Z (b+1) 1 c) (x2 : Z (b+2) 1 c) (x3 : Z (b+3) 1 c) :
    LowCol c := fun m hm =>
  extendColumn shortBands hs ht x0 x1 x2 x3 m (by omega)

end Cup.Rows
