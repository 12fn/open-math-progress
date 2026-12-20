import Mathlib.Data.Nat.Choose.Basic
namespace Packed
def radix : Nat := 2^512

def pairs : Nat → Nat
| 0 => 1
| 1 => 0
| n+2 => (n+1)*pairs n

def clique (p : Nat) : Nat → Nat
| 0 => pairs p + radix * pairs (p+1)
| t+1 => clique p t + clique (p+1) t

def sumTo (f : Nat → Nat) : Nat → Nat
| 0 => f 0
| n+1 => sumTo f n + f (n+1)

def visit (child : Nat → Nat) (p : Nat) : Nat → Nat → Nat → Nat → Nat
| 0, _, out, t => clique p t * child out
| _r+1, 0, out, t => clique p t * child out
| r+1, w+1, out, t =>
  let h := Nat.log2 (w+1) + 1
  let diff := 2^h - 1 - (w+1)
  let lo := if diff = 0 then 0 else Nat.log2 diff + 1
  let g := h-lo
  let rest := (w+1) - (2^h - 2^lo)
  sumTo (fun s => Nat.choose g s *
    visit child p r rest (out + 2^(h+1) - 2^lo - 2^(h-s)) (t+g-s)) g

def dp : Nat → Nat → Nat
| 0, _ => 1
| _r+1, 0 => 0
| r+1, v+1 =>
  let h := Nat.log2 (v+1)
  visit (dp r) (h-r) r (v+1-2^h) 0 0

def result (N : Nat) := dp N (2^N-1)
def digit (t k : Nat) := (t / radix^k) % radix
def entry (N t k : Nat) := digit t k / Nat.choose N k
def validate (N t : Nat) : Bool := (List.range (N+1)).all fun k =>
  let e := entry N t
  decide (0 < e k ∧ e k * Nat.choose N k = digit t k ∧
    (k+2 ≤ N → e k * e (k+2) < e (k+1) * e (k+1)))

def small (N t : Nat) : Bool :=
  let e := entry N t
  decide ((N-1) * e 1 * e (N-1) ≤ N * e 0 * e N)

end Packed
