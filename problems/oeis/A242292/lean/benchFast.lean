import Mathlib
namespace OMA.S_oeis_a242292

/-- p is a primitive prime divisor of 2^n - n: a prime dividing 2^n - n and no 2^k - k with
0 < k < n. -/
def Prim (n p : ℕ) : Prop := p.Prime ∧ p ∣ 2 ^ n - n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ 2 ^ k - k
end OMA.S_oeis_a242292
namespace PrimeCollision
open OMA.S_oeis_a242292

def term (n : ℕ) := 2^n-n

def blockProd (s : ℕ) : ℕ → ℕ
  | 0 => term s
  | d+1 => blockProd s d * blockProd (s+2^d) d

def fastLeaf (m g n : ℕ) : Bool :=
  (decide (g < m) && Nat.gcd (m/g) g == 1) || g^n % m != 0

def fastSweep (s : ℕ) : ℕ → ℕ → Bool
  | 0, w => s == 1 || s == 5 || s == 16 ||
      fastLeaf (term s) (Nat.gcd w (term s)) s
  | d+1, w =>
    let left := blockProd s d
    let t := s+2^d
    fastSweep s d (w % left) && fastSweep t d (w * left % blockProd t d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
example : fastSweep 1 14 1 = true := by decide +kernel
