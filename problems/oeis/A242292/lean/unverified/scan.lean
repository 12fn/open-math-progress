import Std

namespace LargerScan

def term (k : Nat) := 2^k - k

def blockProd (s : Nat) : Nat → Nat
  | 0 => term s
  | d+1 => blockProd s d * blockProd (s+2^d) d

def oldOnly (n m w : Nat) : Bool :=
  let g := Nat.gcd w m
  if g < m && Nat.gcd (m/g) g == 1 then false else g^n % m == 0

def search (s : Nat) : Nat → Nat → IO Unit
  | 0, w => do
    if oldOnly s (term s) w then IO.println s!"possible exception {s}"
  | d+1, w => do
    let left := blockProd s d
    let t := s+2^d
    search s d (w % left)
    search t d (w * left % blockProd t d)
    if d = 11 then
      IO.println s!"done through {t+2^d-1}"
      (← IO.getStdout).flush

#eval search 65537 16 (blockProd 1 16)
