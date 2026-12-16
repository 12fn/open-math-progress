import DGT
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Wide
noncomputable section
namespace Lattice
open _root_.HeightSwitch.Wide.Bounds
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band7800 : Block 7800 8023 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma cover_end : (limit-1)^2 < start 8023 := by decide +kernel
end Lattice
end
end HeightSwitch.Wide
