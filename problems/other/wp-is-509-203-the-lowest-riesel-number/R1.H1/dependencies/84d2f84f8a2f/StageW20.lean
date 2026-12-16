import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table382691 : List ℕ := eval% points 382691 431722 3072 46 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness382691 : Success 382691 := by
  apply wide_end 382691 431722 3072 table382691 46
  · iterate 46 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW20 : List ℕ := [382691]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW20 : ∀ k ∈ extraW20, Success k := by
  unfold extraW20
  exact
    extend witness382691 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW20
