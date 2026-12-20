import Mathlib.Logic.Equiv.Defs

/- Bit planes. A natural number stores one Boolean per lane. Lists of
   such numbers store a small unsigned integer per lane, low plane first. -/
namespace Sort17

def bit (x s : Nat) := (x.testBit s).toNat

def readAt (s : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => bit x s + 2 * readAt s xs

def inc (m : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x ^^^ m) :: inc (x &&& m) xs

theorem halfAdder (x m s : Nat) :
    bit (x ^^^ m) s + 2 * bit (x &&& m) s = bit x s + bit m s := by
  unfold bit
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit s <;> cases m.testBit s <;> decide

@[simp] theorem lenInc (m : Nat) (xs : List Nat) : (inc m xs).length = xs.length := by
  induction xs generalizing m <;> simp [inc, *]

theorem readInc (m s : Nat) (xs : List Nat)
    (h : readAt s xs + bit m s < 2 ^ xs.length) :
    readAt s (inc m xs) = readAt s xs + bit m s := by
  induction xs generalizing m with
  | nil => simp [inc, readAt] at *; omega
  | cons x xs ih =>
    have ha := halfAdder x m s
    simp only [readAt, List.length_cons, Nat.pow_succ] at h
    rw [inc, readAt, ih _ (by omega), readAt]
    omega

def accumulate (d : Nat) : List Nat → List Nat → List Nat
  | [], a => a
  | e :: es, a => accumulate d es (inc ((e >>> d) &&& ((e >>> d) ^^^ e)) a)

def newly (s t : Nat) : List Nat → Nat
  | [] => 0
  | e :: es => ((e.testBit t) && !(e.testBit s)).toNat + newly s t es

theorem sumStep (e s d : Nat) :
    bit ((e >>> d) &&& ((e >>> d) ^^^ e)) s =
    ((e.testBit (d+s)) && !(e.testBit s)).toNat := by
  simp only [bit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
  cases e.testBit (d+s) <;> cases e.testBit s <;> rfl

theorem readSum (s d : Nat) (es a : List Nat)
    (h : readAt s a + es.length < 2 ^ a.length) :
    readAt s (accumulate d es a) = readAt s a + newly s (d+s) es := by
  induction es generalizing a with
  | nil => simp [accumulate, newly]
  | cons e es ih =>
    let m := (e >>> d) &&& ((e >>> d) ^^^ e)
    have hm : bit m s ≤ 1 := by unfold bit; cases m.testBit s <;> decide
    rw [List.length_cons] at h
    have hi := readInc m s a (by omega)
    rw [accumulate, ih _ (by rw [lenInc, hi]; omega), hi, newly, ← sumStep]
    exact Nat.add_assoc _ _ _

-- Borrow bit after processing the digits from least to most significant.
def gtMask : List Nat → List Nat → Nat → Nat
  | a :: as, b :: bs, c => gtMask as bs (c ^^^ ((a ^^^ b) &&& (a ^^^ c)))
  | _, _, c => c

theorem gtCorrect (s : Nat) (as bs : List Nat) (c : Nat) (hl : as.length = bs.length) :
    (gtMask as bs c).testBit s = true ↔
      readAt s as > readAt s bs ∨ (readAt s as = readAt s bs ∧ c.testBit s = true) := by
  induction as generalizing bs c with
  | nil =>
    have : bs = [] := by simpa using hl.symm
    subst bs
    simp [gtMask, readAt]
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      rw [gtMask, ih _ _ (by simpa using hl)]
      simp only [readAt, bit, Nat.testBit_xor, Nat.testBit_and]
      cases a.testBit s <;> cases b.testBit s <;> cases c.testBit s <;>
        simp <;> omega

theorem lenSum (d : Nat) (es a : List Nat) :
    (accumulate d es a).length = a.length := by
  induction es generalizing a <;> simp [accumulate, *]

theorem readShift (s d : Nat) (a : List Nat) :
    readAt s (a.map (· >>> d)) = readAt (d+s) a := by
  induction a <;> simp [readAt, bit, Nat.testBit_shiftRight, *]

end Sort17
