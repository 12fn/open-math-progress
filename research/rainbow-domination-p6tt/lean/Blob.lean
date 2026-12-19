import Pot
import Lean.Elab.Term
open Lean Elab Term
-- Only emits a numeral. The correctness of each imported bit string is
-- established separately by the kernel.
elab "blob% " name:str : term => do
  let a ← IO.FS.readBinFile ("data/" ++ name.getString)
  let mut xs : Array Nat := #[]
  for i in [:((a.size+7)/8)] do
    let mut v := 0
    for j in [:8] do
      if 8*i+j < a.size then
        v := v ||| (a[8*i+j]!.toNat <<< (8*j))
    xs := xs.push v
  let mut shift := 64
  while xs.size > 1 do
    let mut ys := #[]
    for i in [:((xs.size+1)/2)] do
      ys := ys.push (xs[2*i]! ||| ((xs[2*i+1]?.getD 0) <<< shift))
    shift := 2*shift
    xs := ys
  return mkRawNatLit xs[0]!
