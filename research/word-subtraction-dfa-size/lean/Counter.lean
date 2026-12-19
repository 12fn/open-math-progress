import Signals
import Mathlib.Tactic.Ring

namespace Subtraction

variable {n : ℕ} {P : ℕ → Prop}

theorem pulse (hn : 0 < n) (hp : Play n P) (r i : ℕ) (hi : i < n) :
    cell P 88 (r*n+i) ↔ i = 0 := by
  induction r with
  | zero =>
    rw [pulseGate hn hp,past,zero_mul]
    simp [Nat.not_le.mpr hi]
  | succ r ih =>
    rw [pulseGate hn hp,past,Nat.succ_mul,
      show r*n+n+i-n = r*n+i by omega,ih]
    omega

/-- Carry into bit i, extended through the final carry out. -/
def cin (P : ℕ → Prop) (b : ℕ) : ℕ → Prop
  | 0 => True
  | i+1 => cell P 156 (b+i)

theorem carries (hn : 0 < n) (hp : Play n P) (r i : ℕ) (hi : i < n) :
    carry P (r*n+i) ↔ cin P (r*n) i := by
  rw [carry,pulse hn hp r i hi]
  cases i with
  | zero => simp [cin]
  | succ i =>
    simp only [past,cin,Nat.succ_ne_zero,false_or]
    rw [show r*n+i.succ-1 = r*n+i by omega,and_iff_right (by omega)]

open Classical in
noncomputable def digit (p : Prop) : ℕ := if p then 1 else 0

theorem addBit (hn : 0 < n) (hp : Play n P) (r i : ℕ) (hi : i < n) :
    digit (cell P 188 (r*n+i)) + 2 * digit (cin P (r*n) (i+1)) =
    digit (input n P (r*n+i)) + digit (cin P (r*n) i) := by
  rw [cin,propext (outputGate hn hp _),propext (bothGate hn hp _),
      propext (carries hn hp r i hi)]
  by_cases x : input n P (r*n+i) <;> by_cases y : cin P (r*n) i <;> simp [digit,x,y]

/-- Decode the k bits beginning at time b, least significant first. -/
noncomputable def pack (f : ℕ → Prop) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pack f b k + 2^k * digit (f (b+k))

theorem packCongr {f g : ℕ → Prop} {a b k : ℕ}
    (h : ∀ i < k, f (a+i) ↔ g (b+i)) : pack f a k = pack g b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pack,pack,ih (fun i hi => h i (by omega)),propext (h k (by omega))]

theorem addPrefix (hn : 0 < n) (hp : Play n P) (r k : ℕ) (hk : k ≤ n) :
    pack (cell P 188) (r*n) k + 2^k * digit (cin P (r*n) k) =
      pack (input n P) (r*n) k + 1 := by
  induction k with
  | zero => simp [pack,cin,digit]
  | succ k ih =>
    have ih' := ih (by omega)
    have step := congrArg (fun z => 2^k * z) (addBit hn hp r k hk)
    rw [mul_add,mul_add,← mul_assoc] at step
    rw [pack,pack,pow_succ]
    omega

noncomputable def value (n : ℕ) (P : ℕ → Prop) (r : ℕ) :=
  pack (input n P) (r*n) n

theorem firstValue (n : ℕ) (P : ℕ → Prop) : value n P 0 = 0 := by
  unfold value
  suffices ∀ k ≤ n, pack (input n P) (0*n) k = 0 from this n le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : ¬input n P k := by simp [input,past,show ¬n ≤ k by omega]
    rw [pack,ih (by omega)]
    simp [digit,h]

theorem nextValue (hn : 0 < n) (hp : Play n P) (r : ℕ) :
    value n P (r+1) + 2^n * digit (cin P (r*n) n) = value n P r + 1 := by
  have shift : value n P (r+1) = pack (cell P 188) (r*n) n := by
    apply packCongr
    intro i _
    rw [input,past,Nat.succ_mul,show r*n+n+i-n = r*n+i by omega,
      and_iff_right (by omega)]
  rw [shift]
  exact addPrefix hn hp r n le_rfl

theorem counts (hn : 0 < n) (hp : Play n P) (r : ℕ) (hr : r < 2^n) :
    value n P r = r := by
  induction r with
  | zero => exact firstValue n P
  | succ r ih =>
    have h := nextValue hn hp r
    rw [ih (by omega)] at h
    by_cases c : cin P (r*n) n <;> simp [digit,c] at h <;> omega

end Subtraction
