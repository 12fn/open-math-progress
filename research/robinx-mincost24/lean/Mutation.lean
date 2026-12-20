import Fixtures
import Prices

set_option maxHeartbeats 20000000
set_option maxRecDepth 32000

def moved : Schedule :=
  match candidate with
  | [] => []
  | g :: gs => { g with slot := (g.slot + 1) % 23 } :: gs

def duplicate : Schedule :=
  match candidate with
  | g :: _ :: gs => g :: g :: gs
  | _ => []

-- Evaluate the rejection of a changed round, a duplicated pair and a forged total.
theorem rejects :
    roundsOK moved = false ∧ pairsOK duplicate = false ∧
    total minCost24 candidate ≠ 9836 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms rejects
