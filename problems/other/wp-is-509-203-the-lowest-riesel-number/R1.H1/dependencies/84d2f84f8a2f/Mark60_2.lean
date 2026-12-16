import Mark60_1
import SpinChain
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm60_2 : List ℕ := eval% spinMarkers 110413 1591999 1280 39 (atIndex mm60_1 39)
end RieselBatch
