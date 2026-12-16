import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table357491 : List ℕ := eval% points 357491 609338 3072 66 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness357491 : Success 357491 := by
  apply wide_end 357491 609338 3072 table357491 66
  · iterate 66 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW30 : List ℕ := [357491]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW30 : ∀ k ∈ extraW30, Success k := by
  unfold extraW30
  exact
    extend witness357491 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW30
