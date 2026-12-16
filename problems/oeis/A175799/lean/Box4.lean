import LowDegree
namespace PiPrefix.Coeffs
set_option maxRecDepth 40000
set_option maxHeartbeats 0
theorem box4 (d : ℕ) (hd : d ≤ 4) : boxCheck d (allowedOrLarge d) (d+1) [] = true := by
  interval_cases d <;> decide +kernel
#print axioms box4
end PiPrefix.Coeffs
