import MarkerInput
import Mark72_0
namespace RieselBatch
set_option maxHeartbeats 0 in
def mapTest : List ℕ := points% "tiny72.bin" 400152 1 else eval% spinMarkers 113983 3201175 640 0 proposal72
set_option maxHeartbeats 0 in
theorem mapTestEq : atIndex mapTest 0 = atIndex mm72_0 0 := by decide +kernel
end RieselBatch
#print axioms RieselBatch.mapTestEq
