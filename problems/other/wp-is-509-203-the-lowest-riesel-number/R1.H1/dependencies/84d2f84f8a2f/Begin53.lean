import Ready53
namespace RieselBatch

set_option maxHeartbeats 0 in
def begin152713 : List ℕ := eval% markers 152713 1154707 1536 32 prepared152713

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began152713 : Chain 152713 1154707 1536 begin152713 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch
#print axioms RieselBatch.began152713
