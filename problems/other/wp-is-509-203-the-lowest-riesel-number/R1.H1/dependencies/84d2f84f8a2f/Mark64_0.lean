import Number64
import DescOk
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def mm64_0 : List ℕ := eval% spinMarkers 345067 1876573 1024 48 (trim 345067 1876573 proposal64)
end RieselBatch
