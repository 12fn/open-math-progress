import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table277153 : List ℕ := eval% points 277153 429819 3072 46 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness277153 : Success 277153 := by
  apply wide_end 277153 429819 3072 table277153 46
  · iterate 46 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW19 : List ℕ := [277153]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW19 : ∀ k ∈ extraW19, Success k := by
  unfold extraW19
  exact
    extend witness277153 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW19
