import Segments
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table267763 : List ℕ := eval% samples 267763 264115 4096 64 (start 267763 264115 3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness267763 : Success 267763 := by
  apply certified 267763 264115 3 4096 table267763 64
  · iterate 64 apply track_step
    exact track_zero
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.witness267763
