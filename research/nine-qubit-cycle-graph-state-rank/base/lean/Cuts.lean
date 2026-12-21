import Mathlib.Data.Nat.Bitwise

/- Binary Pauli convention (x,z) with site 0 the least significant bit.
   The inputs in Cases.lean are rendered from the JSON records. -/
namespace Audit
abbrev Graph := List (Nat × Nat)
abbrev Word := Nat × Nat
abbrev Entry := Nat × Word

def bit (i : Nat) := 2^i

def zMask (E : Graph) (x : Nat) : Nat :=
  E.foldl (fun z e =>
    z ^^^ (if x &&& bit e.1 != 0 then bit e.2 else 0)
      ^^^ (if x &&& bit e.2 != 0 then bit e.1 else 0)) 0

def support (p : Word) : Nat := p.1 ||| p.2

def only (n : Nat) (E : Graph) (entry : Entry) : Bool :=
  let S := entry.1
  let p := entry.2
  p.1 != 0 && p.1 < bit n && zMask E p.1 == p.2 &&
    (support p &&& S == support p) &&
    (List.range (bit n)).all fun x =>
      x == 0 || (x &&& S != x) || x == p.1 ||
      (zMask E x &&& S != zMask E x)

def clash (p q : Word) : Bool :=
  (support p &&& support q &&& ((p.1 ^^^ q.1) ||| (p.2 ^^^ q.2))) != 0

def letter (p : Word) (i : Nat) : Nat :=
  ((p.1 >>> i) &&& 1) + 2*((p.2 >>> i) &&& 1)

def counts (n : Nat) (E : Graph) (v : Nat) (both : Bool) (rows : List Entry) : Bool :=
  rows.all (fun r => only n E r && (List.range n).countP
    (fun i => r.1 &&& bit i != 0) == n/2+1) &&
  [1,2,3].all fun a =>
    rows.any fun p => letter p.2 v == a &&
      (!both || rows.any fun q => letter q.2 v == a && clash p.2 q.2)

def core (E : Graph) (flip : Nat) (words : List Word) : Bool :=
  words.length == 10 &&
  words.all (fun p => only 5 E (support p,p) &&
    (List.range 5).countP (fun i => letter p i != 0) == 3) &&
  (List.range 5).all (fun i => (List.range 5).all fun j =>
    i == j || [1,2,3].all fun a => words.any fun p =>
      letter p i == a && letter p j != 0) &&
  let affected := words.filter fun p =>
    ((List.range 5).countP fun i => p.1 &&& flip &&& bit i != 0) % 2 == 1
  affected.any fun p => affected.any fun q => clash p q

end Audit

namespace Audit
def score9 (E : Graph) (v : Nat) (rows : List Entry) (target : Nat) : Bool :=
  rows.all (fun r => only 9 E r && (List.range 9).countP
    (fun i => r.1 &&& bit i != 0) == 5) &&
  let cost := [1,2,3].foldl (fun acc a =>
    let G := rows.filter (fun r => letter r.2 v == a)
    let extra := if G.any (fun p => G.any fun q => clash p.2 q.2) then 1 else 0
    if G.isEmpty then acc else acc + 2 * (25-target+extra)) 0
  target <= 24 && cost >= target
end Audit
