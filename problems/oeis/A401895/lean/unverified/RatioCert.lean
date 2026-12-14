import Ratio
namespace A401895.Prefix
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem denominatorCheck120 : (frontier 119).all (edgeChecks (10^120) (10^118)) = true := by
  decide +kernel
end A401895.Prefix
#print axioms A401895.Prefix.denominatorCheck120
