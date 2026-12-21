import Mathlib.Data.Nat.Bitwise

/-! The m-th bit of a natural number is a Boolean wire for labeling m.
A list of wires represents a column of integers, least significant wire first. -/
namespace Periodic

def width : ℕ := 2^16
def ones : ℕ := 2^width - 1
def inv (x : ℕ) := ones ^^^ x

variable {m : ℕ}

theorem ones_bit (hm : m < width) : ones.testBit m = true := by
  simp [ones, Nat.testBit_two_pow_sub_one, hm]

theorem inv_bit (hm : m < width) (x : ℕ) : (inv x).testBit m = !x.testBit m := by
  simp [inv, Nat.testBit_xor, ones_bit hm]

def read (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.bit (x.testBit m) (read m xs)

theorem read_bound (m : ℕ) (xs : List ℕ) : read m xs < 2^xs.length := by
  induction xs with
  | nil => simp [read]
  | cons x xs ih =>
    simp only [List.length_cons, pow_succ, read]
    cases x.testBit m <;> simp [Nat.bit] <;> omega

def constCol : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => (if x.testBit 0 then ones else 0) :: constCol n (x >>> 1)

theorem const_length (n x : ℕ) : (constCol n x).length = n := by
  induction n generalizing x <;> simp_all [constCol]

theorem read_const (hm : m < width) (n x : ℕ) (hx : x < 2^n) :
    read m (constCol n x) = x := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [read, constCol, show x = 0 by omega]
  | succ n ih =>
    rw [constCol, read, ih]
    · have e : (if x.testBit 0 then ones else 0).testBit m = x.testBit 0 := by
        cases x.testBit 0 <;> simp [ones_bit hm]
      rw [e, Nat.bit_testBit_zero_shiftRight_one]
    · rw [Nat.shiftRight_eq_div_pow]
      rw [pow_succ] at hx
      omega

-- Propagate the comparison of the low bits toward the high bits.
def cmp : List ℕ → List ℕ → ℕ → ℕ
  | x :: xs, y :: ys, c => cmp xs ys ((inv x &&& y) ||| ((inv x ||| y) &&& c))
  | _, _, c => c

theorem cmp_bit (hm : m < width) (xs ys : List ℕ) (c : ℕ)
    (hl : xs.length = ys.length) :
    (cmp xs ys c).testBit m = true ↔
    read m xs < read m ys ∨ (read m xs = read m ys ∧ c.testBit m = true) := by
  induction xs generalizing ys c with
  | nil =>
    cases ys <;> simp_all [cmp, read]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [cmp, ih _ _ hl, read, read]
      simp only [Nat.testBit_or, Nat.testBit_and, inv_bit hm]
      cases x.testBit m <;> cases y.testBit m <;> cases c.testBit m <;>
        simp [Nat.bit] <;> omega

theorem less_bit (hm : m < width) (xs ys : List ℕ) (hl : xs.length = ys.length) :
    (cmp xs ys 0).testBit m = true ↔ read m xs < read m ys := by
  simp [cmp_bit hm xs ys 0 hl]

-- Column i of the binary truth table. Append the upper half above the lower half.
def col : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i =>
    if i = n then (2^(2^n) - 1) <<< (2^n)
    else (col n i % 2^(2^n)) ||| (col n i <<< (2^n))

theorem table (n : ℕ) (f : ℕ → Bool) :
    ∃ k < 2^n, ∀ i < n, (col n i).testBit k = f i := by
  induction n with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk, h⟩ := ih
    cases he : f n with
    | false =>
      refine ⟨k, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      by_cases e : i = n
      · subst i
        simp [col, Nat.testBit_shiftLeft, Nat.not_le_of_lt hk, he]
      · simp [col, e, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_or,
              hk, Nat.not_le_of_lt hk, h i (by omega)]
    | true =>
      refine ⟨2^n + k, by rw [pow_succ]; omega, ?_⟩
      intro i hi
      by_cases e : i = n
      · subst i
        simp [col, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hk, he]
      · simp [col, e, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_or,
              h i (by omega)]

end Periodic
