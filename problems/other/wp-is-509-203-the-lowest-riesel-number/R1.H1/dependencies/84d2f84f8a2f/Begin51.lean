import Ready51
namespace RieselBatch

set_option maxHeartbeats 0 in
def begin500621 : List ℕ := eval% markers 500621 1138518 1536 32 prepared500621

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began500621 : Chain 500621 1138518 1536 begin500621 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch
#print axioms RieselBatch.began500621
