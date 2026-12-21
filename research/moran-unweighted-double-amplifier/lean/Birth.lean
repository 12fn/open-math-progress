import Data
namespace Moran
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem mass_Bd : data.mass true = 244117577399624 := by decide +kernel
theorem checked_Bd : data.check true = true := by decide +kernel
end Moran
