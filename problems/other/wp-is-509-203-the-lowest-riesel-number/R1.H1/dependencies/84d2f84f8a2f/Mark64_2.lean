import Mark64_1
import DescOk
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_2 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_1 48)
end RieselBatch
