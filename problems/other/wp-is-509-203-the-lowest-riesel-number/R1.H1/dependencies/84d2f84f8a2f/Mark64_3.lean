import Mark64_2
import DescOk
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_3 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (atIndex mm64_2 48)
end RieselBatch
