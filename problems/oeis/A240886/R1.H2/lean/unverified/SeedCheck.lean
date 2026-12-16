import Pack
import Low
namespace TernaryBound
open Finset

def baseTerm (a x i : ℕ) :=
  if Nat.gcd 210 (729*a+i) = 1 then (Nat.digits 3 i).sum + x - 12 else 0

def unitTerm (a i : ℕ) := if Nat.gcd 210 (729*a+i) = 1 then 1 else 0

def smallRow (a : ℕ) : Bool :=
  decide (((List.range 729).map (unitTerm a)).sum ≤ 168) &&
    (List.range 13).all (fun x =>
      decide (((List.range 729).map (baseTerm a x)).sum ≤ seed x))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 30000000 in
theorem smallRows : (List.range 70).all smallRow = true := by decide +kernel

