import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table103259 : List ℕ := eval% points 103259 615076 2048 100 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness103259 : Success 103259 := by
  apply wide_end 103259 615076 2048 table103259 100
  · iterate 100 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW32 : List ℕ := [103259]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW32 : ∀ k ∈ extraW32, Success k := by
  unfold extraW32
  exact
    extend witness103259 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW32
