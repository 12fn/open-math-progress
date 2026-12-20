import Mathlib.Data.List.Range
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace Dice

/-- Slot 126 is reserved for the tip. -/
def bits : List Nat → Nat
  | [] => 2^126
  | i::l => 2^i ||| bits l

theorem bit_iff (l : List Nat) (i : Nat) :
    (bits l).testBit i = true ↔ i = 126 ∨ i ∈ l := by
  induction l with
  | nil => simp only [bits, Nat.testBit_two_pow, decide_eq_true_eq, List.not_mem_nil, or_false, eq_comm (a := i)]
  | cons a l ih =>
    simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    grind

/-- The packed table gives old slots for sites in the new frame. -/
structure Move where
  tag : Nat
  dst : Nat
  third : Nat
  table : Nat

def Move.pre (m : Move) (j : Nat) : Nat := (m.table >>> (7*j)) % 128

structure Row where
  mem : List Nat
  weight : Nat
  edges : Nat

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, a => a % 128 :: unpack k (a / 128)

inductive Tree where
  | pack (rows : Nat)
  | leaf (data : Row)
  | node (left right : Tree)

def Tree.atRow : Tree → Nat → Row
  | .leaf r, _ => r
  | .pack u, i =>
    let a := u >>> (320*(i%8))
    ⟨unpack (a % 16) (a / 16), (a >>> 128) % 281474976710656, a >>> 176⟩
  | .node l r, i =>
    if i % 2 == 0 then l.atRow (i/2) else r.atRow (i/2)

def Row.child (r : Row) (m : Move) : Nat := (r.edges >>> (16*m.tag)) % 65536

def Row.blocked (r : Row) (m : Move) : Bool := (bits r.mem).testBit m.dst

def Row.good (r : Row) (t : Tree) (n : Nat) (m : Move) : Bool :=
  r.blocked m ||
    (decide (r.child m < n) &&
     (t.atRow (r.child m)).mem.all (fun j => (bits r.mem).testBit (m.pre j)))

def Row.cost (r : Row) (t : Tree) (m : Move) : Nat :=
  if r.blocked m then 0 else (t.atRow (r.child m)).weight

def valid (ms : List Move) (t : Tree) (n p q i : Nat) : Bool :=
  let r := t.atRow i
  decide (0 < r.weight) &&
  r.mem.all (fun j => decide (j < 126)) &&
  ms.all (r.good t n) &&
  decide ((ms.map (r.cost t)).sum * q ≤ r.weight * p)

def block (ms : List Move) (t : Tree) (n p q lo size : Nat) : Bool :=
  (List.range size).all fun i => valid ms t n p q (lo+i)

theorem of_block {ms : List Move} {t : Tree} {n p q lo size i : Nat}
    (h : block ms t n p q lo size) (a : lo ≤ i) (b : i < lo + size) :
    valid ms t n p q i := by
  have e : i = lo + (i-lo) := by omega
  rw [e]
  exact List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))

end Dice
