import Ready60
import SpinChain
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_0 : List ℕ := eval% spinMarkers 110413 1591999 1280 39 (spinSeed 110413 1591999 prepared110413)
end RieselBatch
