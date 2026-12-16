import Ready56
import SpinChain
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm56_0 : List ℕ := eval% spinMarkers 192089 1395688 1280 39 (spinSeed 192089 1395688 prepared192089)
end RieselBatch
