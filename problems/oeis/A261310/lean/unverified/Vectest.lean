import Asym
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def sieveVec : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,0)
  | k+1 =>
    let p := 2*k+3
    let w := sieveVec k
    if p.Prime ∧ p.Coprime 10 then
      (p*w.1,(p-1)*w.2.1,w.2.2+1)
    else w

def cutTest (n k r c : ℕ) : Bool :=
  let v := sieveVec n
  decide (r*v.1 ≤ k*v.2.1 ∧ v.2.2 = c)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
example : cutTest 171 343 82 66 = true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
example : cutTest 599 857 169 194 = true := by decide +kernel
