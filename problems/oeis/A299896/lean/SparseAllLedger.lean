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
def fromCodes (c : Fin 128) (codes : List ℕ) : List ℕ :=
 codes.flatMap fun a => entry c ⟨(a/81)%9,Nat.mod_lt _ (by decide)⟩
   ⟨(a/9)%9,Nat.mod_lt _ (by decide)⟩ ⟨a%9,Nat.mod_lt _ (by decide)⟩
def codes0 : List ℕ := [0, 4, 8, 36, 40, 44, 72, 76, 80, 324, 328, 332, 360, 364, 368, 396, 400, 404, 648, 652, 656, 684, 688, 692, 720, 724, 728]
theorem mask0 (c : Fin 128) : maskLedger 1 c = fromCodes c codes0 := by
  simp +decide only [maskLedger,fromCodes,codes0,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false] <;> rfl
def codes1 : List ℕ := [0, 4, 8, 36, 40, 44, 72, 76, 80, 182, 186, 218, 222, 324, 328, 332, 360, 364, 368, 396, 400, 404, 506, 510, 542, 546, 648, 652, 656, 684, 688, 692, 720, 724, 728]
theorem mask1 (c : Fin 128) : maskLedger 4398046511105 c = fromCodes c codes1 := by
  simp +decide only [maskLedger,fromCodes,codes1,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false] <;> rfl
def codes2 : List ℕ := [0, 4, 8, 20, 24, 36, 40, 44, 56, 60, 72, 76, 80, 164, 168, 180, 184, 188, 200, 204, 216, 220, 224, 236, 240, 324, 328, 332, 344, 348, 360, 364, 368, 380, 384, 396, 400, 404, 488, 492, 504, 508, 512, 524, 528, 540, 544, 548, 560, 564, 648, 652, 656, 668, 672, 684, 688, 692, 704, 708, 720, 724, 728]
theorem mask2 (c : Fin 128) : maskLedger 1116691497985 c = fromCodes c codes2 := by
  simp +decide only [maskLedger,fromCodes,codes2,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false] <;> rfl
def codes3 : List ℕ := [0, 4, 8, 36, 40, 44, 72, 76, 80, 102, 106, 138, 142, 164, 168, 200, 204, 236, 240, 262, 266, 298, 302, 324, 328, 332, 360, 364, 368, 396, 400, 404, 426, 430, 462, 466, 488, 492, 524, 528, 560, 564, 586, 590, 622, 626, 648, 652, 656, 684, 688, 692, 720, 724, 728]
theorem mask3 (c : Fin 128) : maskLedger 144115205389942785 c = fromCodes c codes3 := by
  simp +decide only [maskLedger,fromCodes,codes3,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false] <;> rfl
def codes4 : List ℕ := [0, 4, 8, 36, 40, 44, 72, 76, 80, 110, 114, 146, 150, 180, 184, 188, 216, 220, 224, 254, 258, 290, 294, 324, 328, 332, 360, 364, 368, 396, 400, 404, 434, 438, 470, 474, 504, 508, 512, 540, 544, 548, 578, 582, 614, 618, 648, 652, 656, 684, 688, 692, 720, 724, 728]
theorem mask4 (c : Fin 128) : maskLedger 18015499094851585 c = fromCodes c codes4 := by
  simp +decide only [maskLedger,fromCodes,codes4,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false] <;> rfl
def codes5 : List ℕ := [0, 4, 8, 36, 40, 44, 72, 76, 80, 164, 168, 200, 204, 236, 240, 324, 328, 332, 360, 364, 368, 396, 400, 404, 488, 492, 524, 528, 560, 564, 648, 652, 656, 684, 688, 692, 720, 724, 728]
theorem mask5 (c : Fin 128) : maskLedger 17179869185 c = fromCodes c codes5 := by
  simp +decide only [maskLedger,fromCodes,codes5,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false] <;> rfl
def codes6 : List ℕ := [0, 4, 8, 36, 40, 44, 72, 76, 80, 180, 184, 188, 216, 220, 224, 324, 328, 332, 360, 364, 368, 396, 400, 404, 504, 508, 512, 540, 544, 548, 648, 652, 656, 684, 688, 692, 720, 724, 728]
theorem mask6 (c : Fin 128) : maskLedger 1099511627777 c = fromCodes c codes6 := by
  simp +decide only [maskLedger,fromCodes,codes6,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,List.nil_append,ite_true,ite_false] <;> rfl
def sparseLedger (c : Fin 128) : List ℕ :=
 if residueMasks[c.val]! = 1 then fromCodes c codes0 else
 if residueMasks[c.val]! = 4398046511105 then fromCodes c codes1 else
 if residueMasks[c.val]! = 1116691497985 then fromCodes c codes2 else
 if residueMasks[c.val]! = 144115205389942785 then fromCodes c codes3 else
 if residueMasks[c.val]! = 18015499094851585 then fromCodes c codes4 else
 if residueMasks[c.val]! = 17179869185 then fromCodes c codes5 else
 if residueMasks[c.val]! = 1099511627777 then fromCodes c codes6 else
 ledger c
theorem sparseLedger_eq (c : Fin 128) : sparseLedger c = ledger c := by
 unfold sparseLedger
 split_ifs with h0 h1 h2 h3 h4 h5 h6
 · rw [← mask0, ← h0, ← ledger_eq_mask]
 · rw [← mask1, ← h1, ← ledger_eq_mask]
 · rw [← mask2, ← h2, ← ledger_eq_mask]
 · rw [← mask3, ← h3, ← ledger_eq_mask]
 · rw [← mask4, ← h4, ← ledger_eq_mask]
 · rw [← mask5, ← h5, ← ledger_eq_mask]
 · rw [← mask6, ← h6, ← ledger_eq_mask]
 · rfl
#print axioms sparseLedger_eq
end OpenMath.A299896.BarHistogram
