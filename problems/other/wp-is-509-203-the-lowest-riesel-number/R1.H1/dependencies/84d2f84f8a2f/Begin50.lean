import Ready50
namespace RieselBatch

set_option maxHeartbeats 0 in
def begin504613 : List ℕ := eval% markers 504613 1136459 1536 32 prepared504613

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem began504613 : Chain 504613 1136459 1536 begin504613 32 := by
  iterate 32 apply wide_step
  exact first_point
  all_goals decide +kernel

end RieselBatch
#print axioms RieselBatch.began504613
