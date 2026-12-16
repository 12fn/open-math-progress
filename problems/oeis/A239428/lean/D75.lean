import D74
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def read (w m a d : ℕ) := (a >>> d) &&& units w m

def mark (B m q t : ℕ) := read (2*B+1) m q B <<< t

theorem read_bit (a d : ℕ) (hw : 0 < w) (hj : j < m) :
    (read w m a d).testBit (w*j) = a.testBit (w*j+d) := by
  simp only [read,testBit_and,units_at hw hj,Bool.and_true,testBit_shiftRight,add_comm d]

theorem mark_at {t q : ℕ} (hk : k < B) (ht : t < B)
    (h : (mark B m q t).testBit ((2*B+1)*j+k) = true) :
    k=t ∧ q.testBit ((2*B+1)*j+B) = true := by
  rw [mark,testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨l,hl,he⟩ := units_only (by omega : 0 < 2*B+1)
    (pins_mask (2*B+1) m (q >>> B) _ h.2)
  have hlj : l = j := by
    rcases lt_trichotomy l j with h'|h'|h'
    · have hh := Nat.mul_le_mul_left (2*B+1) h'
      rw [Nat.mul_succ] at hh
      omega
    · exact h'
    · have hh := Nat.mul_le_mul_left (2*B+1) h'
      rw [Nat.mul_succ] at hh
      omega
  subst l
  have ha := h.2
  rw [he,read_bit _ _ (by omega) hl] at ha
  exact ⟨by omega,ha⟩

def sweep (B m a b : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, r => (r,0)
  | t+1, q, r =>
    let step := B-(t+1)
    let x := read (2*B+1) m a (step+1)
    let y := read (2*B+1) m b (2*step+1)
    let q' := shift B (units (2*B+1) m) x y q
    let r' := shift B (units (2*B+1) m) x y r
    let result := sweep B m a b t q' r'
    (result.1,result.2 ||| mark B m q' step)

def Events (B j i a b : ℕ) :=
  ∀ t < B, (a.testBit ((2*B+1)*j+(t+1)) = true ↔ (i+t+1).Prime) ∧
    (b.testBit ((2*B+1)*j+(2*t+1)) = true ↔ (2*(i+t)+1).Prime)

theorem advance {a b t : ℕ} (hi : 0 < i) (hj : j < m) (he : Events B j i a b)
    (ht : t < B) :
    intervalCount (i+t+1) + ((read (2*B+1) m a (t+1)).testBit ((2*B+1)*j)).toNat =
    intervalCount (i+t) + ((read (2*B+1) m b (2*t+1)).testBit ((2*B+1)*j)).toNat := by
  rw [read_bit _ _ (by omega) hj,read_bit _ _ (by omega) hj]
  have h := step_eq (i+t) (by omega)
  simp only [← (he t ht).1,← (he t ht).2] at h
  cases hx : a.testBit ((2*B+1)*j+(t+1)) <;> cases hy : b.testBit ((2*B+1)*j+(2*t+1)) <;>
    simpa [hx,hy] using h

end A239428.Batch
