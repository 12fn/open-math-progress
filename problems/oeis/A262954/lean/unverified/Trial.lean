import Mathlib
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}

def tree (w : ℕ) (f : ℕ → ℕ) (K : ℕ) : ℕ → ℕ → ℕ
  | 0,s => if s < K then 1 else 0
  | d+1,s => if s < K then
      tree w f K d s + (tree w f K d (s+2^d) <<< (w*(f (s+2^d)-f s)))
    else 0

def series (w : ℕ) (f : ℕ → ℕ) (K d : ℕ) :=
  tree w f K d 0 <<< (w*f 0)

def unitSum (w K : ℕ) := ((1 <<< (w*K))-1)/(2^w-1)
def marker (w : ℕ) := 2^(w-1)
def checkBits (w L U A : ℕ) :=
  let mask := marker w*(unitSum w U-unitSum w L)
  ((A+(marker w-2)*unitSum w U) &&& mask) = mask

def tri (i : ℕ) := (i+1)*(i+2)/2
def fourth (x : ℕ) := x^4
def quad (x : ℕ) := x^2
def plus (x : ℕ) := 8*(x+1)^2

def total (w X Y Z H : ℕ) :=
  series w fourth X (Nat.log 2 X + 1) *
    (series w tri Y (Nat.log 2 Y + 1) *
      (series w quad Z (Nat.log 2 Z + 1) + series w plus H (Nat.log 2 H + 1)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem checked16777217 : checkBits 20 1000001 16777217 (total 20 64 5793 4097 1448) := by
  unfold checkBits
  decide +kernel

end Pack
end A262954
