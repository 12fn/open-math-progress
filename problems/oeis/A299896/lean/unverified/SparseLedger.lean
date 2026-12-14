import Prefix
namespace OpenMath.A299896.BarHistogram
open BarData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def entry (c : Fin 128) (x y z : Fin 9) : List ℕ :=
 let u : Code := (c,x,y,z)
 if correct FastChart.locate u then [tag u] else []
def maskLedger (mask : ℕ) (c : Fin 128) : List ℕ :=
 (List.ofFn fun x : Fin 9 => (List.ofFn fun y : Fin 9 =>
 (List.ofFn fun z : Fin 9 => if mask.testBit (16*(x.val%4)+4*(y.val%4)+z.val%4)
 then entry c x y z else []).flatten).flatten).flatten
theorem ledger_eq_mask (c : Fin 128) : ledger c = maskLedger residueMasks[c.val]! c := by
 simp only [ledger, maskLedger, entry, integralCheck, residue, Bool.and_eq_true, ite_and]
def smallLedger (c : Fin 128) : List ℕ :=
 (List.ofFn fun x : Fin 3 => (List.ofFn fun y : Fin 3 =>
 (List.ofFn fun z : Fin 3 => entry c ⟨4*x.val,by omega⟩ ⟨4*y.val,by omega⟩ ⟨4*z.val,by omega⟩).flatten).flatten).flatten
theorem mask_one (c : Fin 128) : maskLedger 1 c = smallLedger c := by rfl
def sparseLedger (c : Fin 128) : List ℕ :=
 if residueMasks[c.val]! = 1 then smallLedger c else ledger c
theorem sparseLedger_eq (c : Fin 128) : sparseLedger c = ledger c := by
 unfold sparseLedger
 split
 · rename_i h
   rw [← mask_one, ← h, ← ledger_eq_mask]
 · rfl
#print axioms sparseLedger_eq
end OpenMath.A299896.BarHistogram
