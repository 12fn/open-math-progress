import Mark64_7
import DescOk
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_8 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_7 48)
end RieselBatch
