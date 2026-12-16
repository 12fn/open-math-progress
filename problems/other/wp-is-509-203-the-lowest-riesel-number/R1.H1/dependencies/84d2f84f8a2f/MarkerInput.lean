import TuneOk
section
open Lean Elab Term
namespace RieselBatch
private partial def readPoint (a : ByteArray) (i w : Nat) : Nat :=
  if w ≤ 8 then
    Id.run do
      let mut z := 0
      for j in [0:w] do
        z := z*256 + a[i+w-1-j]!.toNat
      return z
  else
    let u := w/2
    (readPoint a i u) + (readPoint a (i+u) (w-u) <<< (8*u))

elab "points% " f:str w:num l:num " else " fallback:term : term => do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / f.getString
  if ← path.pathExists then
    let a ← IO.FS.readBinFile path
    let len := w.getNat
    let size := l.getNat
    if a.size != len * size then throwError "marker file has incorrect length"
    let mut vals := #[]
    for j in [0:size] do
      vals := vals.push (mkRawNatLit (readPoint a (j*len) len))
    return ← Meta.mkListLit (mkConst ``Nat) vals.toList
  else elabTerm fallback (some (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)))
end RieselBatch
end
