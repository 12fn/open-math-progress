import PQDigits
open Finset OMA.S_oeis_a268298
namespace A268298

def pqT (N p : ℕ) : Bool :=
  p%2 == 0 || p%3 == 0 || N%p != 0

def pqLine (q i N : ℕ) : Bool :=
  let x := q*i
  pqT N (x+1) && pqT N (x+4) && pqT N (x+(q-1)) &&
    pqT N (x+q/3) && pqT N (x+(q/3+1)) && pqT N (x+2*q/3) && pqT N (x+(2*q/3+1))

def pqTable (q x N : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => pqLine q (x+i) N && pqTable q x N i

def pqLowFixed (q : ℕ) := pqPolynomial q (q^2+1) (3*q^2+1) 10 16

def pqHighRow (q : ℕ) := pqTable q (107*q/20) (pqHigh q).natAbs 290
def pqLowRow (q : ℕ) := pqTable q (5*q/28) (pqLowFixed q).natAbs (q/100+2)

def pqTestRow (q : ℕ) : Prop :=
  100 ≤ q → q.Coprime (Nat.factorial 83) → (q < 1152 → pqHighRow q=true) ∧ pqLowRow q=true

instance (q : ℕ) : Decidable (pqTestRow q) := by unfold pqTestRow;infer_instance
