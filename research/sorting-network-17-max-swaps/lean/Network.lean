import Planes

namespace Sort17

abbrev Wire := Fin 17
abbrev Gate := Wire × Wire
abbrev Input := Wire → Wire
abbrev Columns := Wire → Nat

def writePair {α : Type} (p : Wire → α) (g : Gate) (u v : α) : Wire → α :=
  fun j => if j = g.1 then u else if j = g.2 then v else p j

def compareKeys (p : Input) (g : Gate) : Input :=
  if (p g.2).val < (p g.1).val then writePair p g (p g.2) (p g.1) else p

def swaps : List Gate → Input → Nat
  | [], _ => 0
  | g :: gs, p =>
    (if (p g.2).val < (p g.1).val then 1 else 0) + swaps gs (compareKeys p g)

-- tally r counts the swaps with smaller key strictly below r.
def tally (r : Nat) : List Gate → Input → Nat
  | [], _ => 0
  | g :: gs, p =>
    (if (p g.2).val < (p g.1).val ∧ (p g.2).val < r then 1 else 0) + tally r gs (compareKeys p g)

-- A set bit denotes a small key. The minimum is small if either input is.
def compareBits (x : Columns) (g : Gate) : Columns :=
  writePair x g (x g.1 ||| x g.2) (x g.1 &&& x g.2)

def flag (x : Columns) (g : Gate) : Nat := x g.2 &&& (x g.1 ^^^ x g.2)

def traceBits : List Gate → Columns → List Nat
  | [], _ => []
  | g :: gs, x => flag x g :: traceBits gs (compareBits x g)

def Rep (p : Input) (r : Nat) (x : Columns) (s : Nat) : Prop :=
  ∀ j, (x j).testBit s = true ↔ (p j).val < r

theorem stepRep {p : Input} {r : Nat} {x : Columns} {s : Nat}
    (h : Rep p r x s) (g : Gate) :
    Rep (compareKeys p g) r (compareBits x g) s := by
  unfold Rep at h
  intro j
  unfold compareKeys compareBits writePair
  simp only [ite_apply]
  split_ifs <;> subst_vars <;> simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
    Bool.and_eq_true, h] <;> omega

theorem flagSpec {p : Input} {r : Nat} {x : Columns} {s : Nat}
    (h : Rep p r x s) (g : Gate) :
    (flag x g).testBit s = true ↔ (p g.2).val < r ∧ r ≤ (p g.1).val := by
  rw [flag, Nat.testBit_and, Nat.testBit_xor, ← h, ← Nat.not_lt, ← h]
  cases (x g.2).testBit s <;> cases (x g.1).testBit s <;> decide

theorem tallyStep {r s t : Nat} {p : Input} {x : Columns}
    (h : Rep p r x s) (k : Rep p (r+1) x t) (gs : List Gate) :
    tally (r+1) gs p = tally r gs p + newly s t (traceBits gs x) := by
  induction gs generalizing x p with
  | nil => rfl
  | cons g gs ih =>
    rw [tally, tally, traceBits, newly, ih (stepRep h g) (stepRep k g)]
    have hf : ((flag x g).testBit t && !(flag x g).testBit s) = true ↔
        (p g.2).val < (p g.1).val ∧ (p g.2).val = r := by
      rw [Bool.and_eq_true, Bool.not_eq_true', flagSpec k, ← Bool.not_eq_true, flagSpec h]
      omega
    cases he : ((flag x g).testBit t && !(flag x g).testBit s) <;>
      rw [he] at hf <;>
      simp only [Bool.false_eq_true, false_iff, true_iff, Bool.toNat_true,
        Bool.toNat_false] at hf ⊢ <;> split <;> split <;> omega

theorem tallyZero (gs : List Gate) (p : Input) : tally 0 gs p = 0 := by
  induction gs generalizing p <;> simp [tally, *]

theorem tallyAll (gs : List Gate) (p : Input) : tally 17 gs p = swaps gs p := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih => simp [tally, swaps, ih, (p g.2).isLt]

end Sort17
