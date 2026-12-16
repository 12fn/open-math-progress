import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table98939 : List ℕ := eval% points 98939 575144 3072 62 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness98939 : Success 98939 := by
  apply wide_end 98939 575144 3072 table98939 62
  · iterate 62 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW28 : List ℕ := [98939]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW28 : ∀ k ∈ extraW28, Success k := by
  unfold extraW28
  exact
    extend witness98939 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW28
