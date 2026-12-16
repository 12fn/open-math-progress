import TuneOk
section
open Lean Elab Term
namespace RieselBatch
private partial def readWordGroup (a : ByteArray) (i w : Nat) : Nat :=
  if w ≤ 1 then
    (a.extract i (i+8)).toUInt64LE!.toNat
  else
    let u := w/2
    (readWordGroup a i u) + (readWordGroup a (i+8*u) (w-u) <<< (64*u))

elab "words8% " f:str w:num l:num " else " fallback:term : term => do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / f.getString
  if ← path.pathExists then
    let a ← IO.FS.readBinFile path
    let len := w.getNat
    let size := l.getNat
    if len == 0 || len % 8 != 0 || a.size != len * size then throwError "marker file has incorrect length"
    let mut vals := #[]
    for j in [0:size] do
      vals := vals.push (mkRawNatLit (readWordGroup a (j*len) (len/8)))
    return ← Meta.mkListLit (mkConst ``Nat) vals.toList
  else elabTerm fallback (some (mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)))
end RieselBatch
end
