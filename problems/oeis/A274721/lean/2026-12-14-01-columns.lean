import Anchor
namespace OMA.A274721
open Finset OMA.S_oeis_a274721

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total f i + f i

def column (d : ℕ → ℕ) (i : ℕ) : ℕ := total (fun j => d j * d (i-j)) (i+1)

def carry (B : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (carry B d i + column d i) / B

def balanced (B : ℕ) (d : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => balanced B d i && decide
    (B ∣ carry B d i + column d i ∧ B ≤ 1024*d i ∧ 1024*(d i+1)+B ≤ 1024*B)

def blocks (B r : ℕ) : ℕ → List ℕ
  | 0 => [r]
  | i+1 =>
    let l := blocks B r i
    let d := fun j => l[j]?.getD 0
    let z := (carry B d (i+1) + column d (i+1)) % B
    l ++ [(z * ((r*((B+1)/2)) % B)) % B]

def sample (p : ℕ) : ℕ → ℕ
  | 0 => 4
  | i+1 =>
    let z := sample p i
    ((z^3+3*z)/2) % (17^(min p (2^(i+1))))

def testDigits (i : ℕ) := (blocks (17^6000000) (sample 6000000 23) 9)[i]?.getD 0

theorem testBalanced : balanced (17^6000000) testDigits 10 = true := by decide +kernel
#print axioms testBalanced
