import MarkerInput
import Mark72_0
namespace RieselBatch
set_option maxHeartbeats 0 in
def mapAll : List ℕ := points% "test72.bin" 400152 79 else eval% spinMarkers 113983 3201175 640 78 proposal72
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem mapAllEq : mapAll = mm72_0 := by decide +kernel
end RieselBatch
#print axioms RieselBatch.mapAllEq
