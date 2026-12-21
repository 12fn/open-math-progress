import Data
namespace Moran
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem mass_dB : data.mass false = 162604170392180 := by decide +kernel
theorem checked_dB : data.check false = true := by decide +kernel
end Moran
