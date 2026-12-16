import Mathlib
namespace PrimeCollision

def checkUp (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | r+1 => f (r+1) && checkUp f r

def goodA (l t i h A : ℕ) : Bool :=
  if A ≤ 1 ∨ h % A ≠ 0 then true else
    let k := 2^i*A
    let n := (l*k-h)/t
    decide (k < 3 ∨ n ≤ k ∨ l*k ≠ t*n+h ∨ k^l ≠ 2^h*n^t)

def goodJ (l t i j : ℕ) : Bool :=
  let h := l*i-t*j
  if h < 3^t ∨ h % 2^min i j ≠ 0 then true
  else checkUp (goodA l t i h) h

def okRelations : Bool :=
  checkUp (fun l => checkUp (fun t => if l ≤ t then true else
    checkUp (fun i => checkUp (fun j => goodJ l t i (j-1)) 25) 24) 5) 15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem relations_test : okRelations = true := by decide +kernel
