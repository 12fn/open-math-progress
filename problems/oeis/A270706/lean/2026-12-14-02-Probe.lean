import Mathlib
namespace A270706
def triMask : ℕ → ℕ
  | 0 => 0
  | n+1 => triMask n ||| (1 <<< (n*(n+1)/2))
abbrev Masks := ℕ × ℕ
def joinM (a b : Masks) : Masks :=
  (a.1 ||| b.1, a.2 ||| b.2 ||| (a.1 &&& b.1))
def moveM (a : Masks) (d : ℕ) : Masks := (a.1 <<< d, a.2 <<< d)
def squareM (a : ℕ) : ℕ → Masks
  | 0 => (0,0)
  | n+1 => joinM (squareM a n) (a <<< ((n+1)^2),0)
def quarticM (a : Masks) : ℕ → Masks
  | 0 => (0,0)
  | n+1 => joinM (quarticM a n)
      (joinM (moveM a ((n+1)^3*n/2)) (moveM a ((n+1)^3*(n+2)/2)))
def singles : ℕ := 2 ||| 8 ||| (1 <<< 90) ||| (1 <<< 438) ||| (1 <<< 480) ||| (1 <<< 7108)
def testMask (a : Masks) (N : ℕ) := ((a.2 ||| (a.1 &&& singles)) &&& ((1 <<< N)-1)) == ((1 <<< N)-2)
end A270706
open A270706
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
example : testMask (quarticM (squareM (triMask 1449) 1024) 32) 1048576 = true := by decide +kernel
