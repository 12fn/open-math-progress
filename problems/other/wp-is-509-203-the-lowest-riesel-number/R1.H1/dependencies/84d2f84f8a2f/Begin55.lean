import Ready55
namespace RieselBatch

set_option maxHeartbeats 0 in
def begin502541 : List ℕ := eval% markers 502541 1199930 1536 32 prepared502541

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began502541 : Chain 502541 1199930 1536 begin502541 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch
#print axioms RieselBatch.began502541
