import Ready52
namespace RieselBatch

set_option maxHeartbeats 0 in
def begin350107 : List ℕ := eval% markers 350107 1144101 1536 32 prepared350107

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began350107 : Chain 350107 1144101 1536 begin350107 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch
#print axioms RieselBatch.began350107
