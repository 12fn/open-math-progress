import Base
namespace A262954.Pack
open Finset
variable {A L n K : ℕ} {f : ℕ → ℕ}

def stripe (L : ℕ) := 1023 * unitSum 40 L
def slot (L A : ℕ) := (A &&& stripe L) % 1099511627775
def score (L A : ℕ) :=
  slot L A + slot L (A >>> 10) + slot L (A >>> 20) + slot L (A >>> 30)
def exactTest (L U X Y Z H T : ℕ) : Prop :=
  let A := total 10 X Y Z H + 510 * unitSum 10 U
  let M := 512 * (unitSum 10 U - unitSum 10 L)
  X*Y*(Z+H) + 510*U ≤ score T A ∧ A &&& M = M

end A262954.Pack
