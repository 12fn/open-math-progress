import TestNat
namespace Lift
def idx (x a : Nat) : Nat := if a < 31 then (31-x+a)%31 else a

def elem (L : List Nat) (i a : Nat) := ((L[i]! / 32^a) % 32) % 31
def trial (L : List Nat) (i : Nat) : Bool :=
  testAll (fun s =>
    let c := total (fun a => if elem L i a == s then 1 else 0) 154
    c == 4 || c == 5) 31 &&
  testAll (fun j => testAll (fun z => (i == j && z == 0) ||
    total (fun a => if elem L i a == (z + elem L j (idx z a)) % 31 then 1 else 0) 154 == 4) 31) 5

end Lift
