import MarkerInput
namespace RieselBatch
def computedSmall : List ℕ := points% "absent-small.bin" 8 4 else eval% spinMarkers 13 17 3 3 7
theorem checkComputed : computedSmall = spinMarkers 13 17 3 3 7 := by decide +kernel
end RieselBatch
#print axioms RieselBatch.checkComputed
