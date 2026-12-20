"""Emit an explicit Lean witness. The resulting theorem is existential."""
import sys
from pathlib import Path
squares = Path(sys.argv[1]).read_text().splitlines()
k = len(squares)
print('''import Mathlib.Data.Fintype.Card

namespace MOFS

abbrev Ix := Fin 10
abbrev Square := Ix → Ix → Bool

def sum10 (f : Ix → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9

def Balanced (x : Square) : Prop :=
  ∀ i : Ix, (sum10 fun j => (x i j).toNat) = 5 ∧
            (sum10 fun j => (x j i).toNat) = 5

def occurrences (x y : Square) (u v : Bool) : Nat :=
  sum10 fun i => sum10 fun j => ((x i j == u) && (y i j == v)).toNat

def Orthogonal (x y : Square) : Prop :=
  occurrences x y false false = 25 ∧ occurrences x y false true = 25 ∧
  occurrences x y true false = 25 ∧ occurrences x y true true = 25

def Family {k : Nat} (s : Fin k → Square) : Prop :=
  (∀ i, Balanced (s i)) ∧ (∀ i j, i ≠ j → Orthogonal (s i) (s j))

def decode (n : Nat) : Square :=
  fun i j => n.testBit (10*i.val + j.val)

def codes : Nat → Nat''')
for i, s in enumerate(squares):
    print(f'  | {i} => {int(s[::-1],2)}')
print(f'''  | _ => 0

def witness (i : Fin {k}) : Square := decode (codes i.val)

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem verified : Family witness := by
  unfold Family Balanced Orthogonal
  decide +kernel

theorem result : ∃ s : Fin {k} → Square, Family s := ⟨witness, verified⟩

#print axioms result
''')
print(Path(__file__).with_name("End.txt").read_text(), end="")
