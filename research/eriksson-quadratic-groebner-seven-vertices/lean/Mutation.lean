import Seven

namespace Seven

-- Deliberately make every congruence vacuous. The outside enumeration
-- will now accept even the empty product as a competitor of nonempty B.
def eraseTests (c : Chart) : Chart :=
  { c with cuts := c.cuts.map fun k => { k with modulus := 1 } }

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem combCorruption :
    valid Comb.config Comb.c1 = true ∧
    valid Comb.config (eraseTests Comb.c1) = false :=
  ⟨Comb.ok1, by decide +kernel⟩

theorem balancedCorruption :
    valid Balanced.config Balanced.c0 = true ∧
    valid Balanced.config (eraseTests Balanced.c0) = false :=
  ⟨Balanced.ok0, by decide +kernel⟩

#print axioms combCorruption
#print axioms balancedCorruption
end Seven
