import D73
namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}



def move (up dn eq q : ℕ) :=
  (up &&& (q >>> 1)) ||| (dn &&& (q <<< 1)) ||| (eq &&& q)

def shift (B u x y q : ℕ) :=
  let z := x &&& y
  let up := expand (2*B+1) (y ^^^ z)
  let dn := expand (2*B+1) (x ^^^ z)
  let eq := expand (2*B+1) (u ^^^ (x ^^^ y))
  move up dn eq q

def Tape (B j t v q : ℕ) (P : ℕ → Prop) :=
  ∀ d, t ≤ d → d+t ≤ 2*B → q.testBit ((2*B+1)*j+d) = true → P (v+d-B)

variable {t v v' q x y : ℕ} {P : ℕ → Prop}

theorem shift_tape (hj : j < m) (ht : Tape B j t v q P)
    (hx : Pins (2*B+1) m x) (hy : Pins (2*B+1) m y)
    (hv : v' + (x.testBit ((2*B+1)*j)).toNat = v + (y.testBit ((2*B+1)*j)).toNat) :
    Tape B j (t+1) v' (shift B (units (2*B+1) m) x y q) P := by
  intro d hd hu h
  have hk : d < 2*B+1 := by omega
  have hz := pins_and y hx
  have he : Pins (2*B+1) m (units (2*B+1) m) := fun _ h => h
  simp only [shift,move,testBit_or,testBit_and,expand_bit hj hk (pins_xor hy hz),
    expand_bit hj hk (pins_xor hx hz),expand_bit hj hk (pins_xor he (pins_xor hx hy)),
    testBit_xor,units_at (by omega : 0 < 2*B+1) hj,
    testBit_shiftRight,testBit_shiftLeft] at h
  have ha := ht (d+1) (by omega) (by omega)
  have hb := ht (d-1) (by omega) (by omega)
  have hc := ht d (by omega) (by omega)
  have h₁ : 1+((2*B+1)*j+d) = (2*B+1)*j+(d+1) := by omega
  have h₂ : (2*B+1)*j+d-1 = (2*B+1)*j+(d-1) := by omega
  cases h₃ : x.testBit ((2*B+1)*j) <;> cases h₄ : y.testBit ((2*B+1)*j) <;>
    simp [h₁,h₂,h₃,h₄,show (2*B+1)*j+d ≥ 1 by omega] at h hv
  · rw [hv]; exact hc h
  · rw [hv,show v+1+d = v+(d+1) by omega]; exact ha h
  · rw [show v'+d=v+(d-1) by omega];exact hb h
  · rw [hv];exact hc h

theorem tape_center (ht : Tape B j t v q P) (hb : t ≤ B)
    (hq : q.testBit ((2*B+1)*j+B) = true) : P v := by
  simpa using ht B hb (by omega) hq

end A239428.Batch
