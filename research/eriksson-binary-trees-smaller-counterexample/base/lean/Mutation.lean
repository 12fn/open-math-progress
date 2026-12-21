import Comb
import Fork
import Split

namespace Nine

-- Deliberately make every congruence vacuous. The outside enumeration
-- will now accept even the empty product as a competitor of nonempty B.
def eraseTests (c : Chart) : Chart :=
  { c with cuts := c.cuts.map fun k => { k with modulus := 1 } }

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem combCorruption :
    valid Comb.config Comb.c6 = true ∧
    valid Comb.config (eraseTests Comb.c6) = false :=
  ⟨Comb.ok6, by decide +kernel⟩

#print axioms combCorruption
theorem forkCorruption :
    valid Fork.config Fork.c6 = true ∧
    valid Fork.config (eraseTests Fork.c6) = false :=
  ⟨Fork.ok6, by decide +kernel⟩

#print axioms forkCorruption
theorem splitCorruption :
    valid Split.config Split.c0 = true ∧
    valid Split.config (eraseTests Split.c0) = false :=
  ⟨Split.ok0, by decide +kernel⟩

#print axioms splitCorruption
end Nine
